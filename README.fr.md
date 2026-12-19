# locus

[![Go Reference](https://pkg.go.dev/badge/code.hybscloud.com/locus.svg)](https://pkg.go.dev/code.hybscloud.com/locus)
[![Coverage](https://codecov.io/gh/hayabusa-cloud/locus/branch/main/graph/badge.svg)](https://codecov.io/gh/hayabusa-cloud/locus)
[![License](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)
[![Benchmarks](https://github.com/hayabusa-cloud/locus/actions/workflows/benchmarks.yml/badge.svg)](https://github.com/hayabusa-cloud/locus/actions/workflows/benchmarks.yml)

[English](README.md) | [简体中文](README.zh-CN.md) | [Español](README.es.md) | [日本語](README.ja.md) | [Français](README.fr.md)

Indexation spatiale sans verrou et événements de région pour Go.

## Vue d’ensemble

Le paquet locus est une bibliothèque Go qui permet d’interroger un espace en deux ou trois dimensions et de suivre les entrées et sorties des entités dans une région. Chaque entité possède un identifiant et une forme. Elle appartient à la région si sa forme et la région ont au moins un point en commun.

Un instantané permet d’effectuer plusieurs recherches sur une même version pendant que d’autres goroutines modifient l’espace. Entre deux instantanés, une entité peut entrer dans une région lors d’une mise à jour et en sortir dès la suivante.

Pour observer les deux changements, ouvrez un abonnement avec `Watch`. L’enregistrement de la version initiale et le début du suivi se font en une seule opération atomique. Si une entité entre ou sort pendant la lecture de la liste initiale, vous pourrez lire ensuite l’événement `Enter` ou `Exit` correspondant.

## Installation

```sh
go get code.hybscloud.com/locus
```

Le paquet locus nécessite Go 1.27 ou une version ultérieure sous Linux 64 bits. Il utilise `iox` pour indiquer quand poursuivre ou réessayer et `spin` pour espacer les tentatives d’écriture concurrentes. L’application déclenche les opérations et gère le temps, le réseau et ses propres règles.

## Formes et régions

En deux dimensions, utilisez des points, des disques et des rectangles. En trois dimensions, utilisez des points, des boules et des boîtes. Choisissez une unité commune aux coordonnées et aux rayons. Les constructeurs acceptent des coordonnées entières de `-locus.Limit` à `locus.Limit` et des rayons entiers de zéro à `locus.Limit`.

Un point sur le bord d’un disque appartient au disque. La méthode `Intersects` permet de tester directement si deux formes se rencontrent.

```go
disk, err := locus.Circle(0, 0, 10)
if err != nil {
	panic(err)
}
for _, x := range []int32{10, 11} {
	p, err := locus.Point(x, 0)
	if err != nil {
		panic(err)
	}
	fmt.Println(x, disk.Intersects(p))
}
// 10 true
// 11 false
```

## Opérations sur un espace

Passez à `locus.New` le nombre de dimensions et les capacités souhaitées. Prévoyez au moins un emplacement pour les entités, un pour les instantanés et un pour les écritures. Fixez `Config.Subscriptions` au nombre d’abonnements simultanés dont vous avez besoin. Laissez ce champ à zéro si vous souhaitez seulement mettre à jour des entités et interroger des instantanés.

| API | Utilisation |
|-----|------|
| `New`, `Config`, `Bytes` | Créer un espace et consulter ses capacités et la mémoire réservée |
| `Point`, `Point3`, `Circle`, `Sphere`, `Rect`, `Box` | Construire une forme |
| `Shape.Bounds` | Lire les coordonnées minimale et maximale sur chaque axe |
| `Insert`, `Replace`, `Remove` | Ajouter, modifier ou supprimer une entité |
| `Snapshot`, `Lookup`, `Query`, `Next`, `Release` | Consulter une version de l’espace |
| `Watch`, `Initial`, `Region`, `Read` | Lister les membres initiaux, déplacer la région et lire les changements |
| `Close`, `Cancel` d’un abonnement | Fermer l’abonnement et finir de lire les événements, ou abandonner ceux qui restent |
| `Close`, `Settled` d’un espace | Fermer l’espace et vérifier si les ressources de lecture et d’écriture ont été libérées |

`Replace` conserve l’identifiant de l’entité. Après sa suppression par `Remove`, toute nouvelle entité reçoit un autre identifiant, même si elle occupe la même position.

### Un point sort du disque

L’[exemple d’abonnement](examples/watch/main.go) insère le point `(10, 0)`, ouvre un abonnement sur le disque précédent et prend un instantané. Il déplace ensuite le point en `(11, 0)` avant de lire les résultats.

```sh
GOWORK=off go run code.hybscloud.com/locus/examples/watch
```

```text
moved outside at version 4
initial members at version 3: 1
snapshot matches at version 3: 1
Exit at version 4
closed at version 5, read through 4
settled: true
```

`Initial` et la recherche sur l’instantané retrouvent tous deux le point à la version 3. Même si l’application a déjà fermé l’abonnement au moment d’appeler `Read`, elle reçoit l’événement `Exit` de la version 4. La fermeture à la version 5 ne produit aucune sortie supplémentaire.

### Lecture par lots

Fournissez à `Next`, `Initial` et `Read` un tampon non vide et un nombre maximal de visites strictement positif. La taille du tampon limite le nombre de résultats. Le nombre de visites limite la portion de l’index ou de l’historique examinée à chaque appel. Une visite peut ne produire aucun résultat.

Pour une recherche sur un instantané, traitez `dst[:n]` après chaque appel à `Next`. Dans l’[exemple de recherche](example_test.go), le premier appel examine la racine de l’arbre et renvoie `(0, iox.ErrMore)`. Le suivant trouve une entité et renvoie à nouveau `iox.ErrMore`. Si vous cherchez simplement à savoir si la région est occupée, vous pouvez vous arrêter là. Appelez `Release` une fois que le dernier lecteur a terminé d’utiliser l’instantané.

Confiez chaque curseur et chaque abonnement à un seul propriétaire. Recueillez `dst[:n]` à chaque appel à `Initial`, y compris celui qui renvoie `nil`, avant de passer à `Read`. Traitez ensuite `dst[:batch.Count]` avant d’examiner l’erreur renvoyée par `Read`. Chacun des trois résultats suivants peut accompagner un lot de changements.

| Résultat | Suite à donner |
|---|---|
| `iox.ErrMore` | Reprenez la même opération, même si l’appel n’a produit aucun résultat. |
| `iox.ErrWouldBlock` | `Read` a atteint la version observée au début de l’appel. Reprenez la lecture après une nouvelle mise à jour. |
| `nil` | `Next` ou `Initial` a terminé. Pour `Read`, l’abonnement a atteint sa version de fermeture `Batch.Closed` et libéré son emplacement. |

### Une version en deux lectures

Un abonnement signale les changements dans la liste des membres. Le déplacement d’un point à l’intérieur de la région ne produit aucun événement. En revanche, un seul appel à `Region` peut faire entrer plusieurs points à la fois.

Dans l’[exemple des deux points](example_test.go), la région s’agrandit à la version 5 et englobe les deux points. Le tampon ne peut contenir qu’un seul changement.

| Appel à `Read` | Événement | `Change.Version` | `Batch.Through` | Résultat |
|---|---|---|---|---|
| 1 | `Enter` | 5 | 4 | `iox.ErrMore` |
| 2 | `Enter` | 5 | 5 | `iox.ErrWouldBlock` |

`Batch.Through` indique la dernière version que l’abonnement a fini d’examiner. Les deux points sont entrés ensemble. Attendez donc que `Through` atteigne 5 avant de publier la nouvelle liste des membres. Même une version sans événement peut faire avancer `Through`.

Pour conserver les événements en attente, appelez `Close`, terminez `Initial` et appelez `Read` jusqu’à obtenir `nil`. Lors de la dernière lecture, `Batch.Through` indique la version qui précède immédiatement `Batch.Closed`. Pour abandonner les événements non lus, appelez `Cancel`. [Contrat de l’API](spec.md)

## Stockage et progression

`New` réserve quatre blocs de mémoire, chacun assez grand pour contenir une copie de l’index spatial, ainsi que les emplacements de lecture et d’écriture prévus par la configuration. Les opérations suivantes réutilisent cette mémoire. Le paquet locus trie les formes selon la clé de Morton de leur centre. La boîte englobante de chaque sous-arbre permet d’écarter des branches entières lors d’une recherche. Dans le pire des cas, la recherche examine toutes les entités.

Pour mettre l’index à jour, un écrivain copie le bloc courant, modifie la copie et la publie en une seule opération de comparaison et d’échange à cohérence séquentielle. Le temps de copie est proportionnel aux capacités configurées pour les entités et les abonnements. Avant de réutiliser un bloc, il peut être nécessaire de vérifier quels blocs servent encore aux écrivains, aux instantanés et aux abonnements. [Algorithme](formal/machine.md) · [Coûts en temps et en mémoire](formal/refine.md#resource-and-progress-bounds)

Pour les mises à jour et la prise d’instantanés, la progression sans verrou est garantie à l’échelle du système. Elle suppose que de la mémoire et des emplacements d’écriture sont disponibles, que les opérations atomiques progressent et que l’application respecte la durée de vie des ressources. Un appel donné peut devoir réessayer indéfiniment.

Un abonnement en pause peut retenir assez d’historique pour empêcher une nouvelle mise à jour. Une écriture qui renvoie `iox.ErrWouldBlock` n’a rien publié. Poursuivre la lecture d’un abonnement ou libérer un instantané peut rendre un bloc disponible. Tant qu’un emplacement d’écriture reste libre, la fermeture d’un espace ou d’un abonnement peut réutiliser le bloc courant.

## Tests

Exécutez les tests Go depuis la racine du dépôt locus. Ils comparent la géométrie et l’historique des événements à des implémentations indépendantes, explorent les ordres possibles d’un petit ensemble d’opérations concurrentes, exécutent le détecteur de courses de données et vérifient les allocations au premier appel puis lors des appels suivants.

```sh
bash verify.sh go
```

Le [guide de mesure](bench.md) explique comment mesurer le débit et la latence.

## Licence

[MIT](LICENSE). ©2026 [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com)
