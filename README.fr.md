# locus

[![Go Reference](https://pkg.go.dev/badge/code.hybscloud.com/locus.svg)](https://pkg.go.dev/code.hybscloud.com/locus)
[![Coverage](https://codecov.io/gh/hayabusa-cloud/locus/branch/main/graph/badge.svg)](https://codecov.io/gh/hayabusa-cloud/locus)
[![License](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)
[![Benchmarks](https://github.com/hayabusa-cloud/locus/actions/workflows/benchmarks.yml/badge.svg)](https://github.com/hayabusa-cloud/locus/actions/workflows/benchmarks.yml)

[English](README.md) | [简体中文](README.zh-CN.md) | [Español](README.es.md) | [日本語](README.ja.md) | [Français](README.fr.md)

Indexation spatiale sans verrou et événements de région pour Go.

Locus indexe des points, des disques et des rectangles en deux dimensions, ou des points, des boules et des boîtes en trois dimensions. Un instantané permet d’interroger une version pendant que d’autres goroutines modifient l’espace. Un abonnement énumère les entités qui intersectent la région à son ouverture, puis signale chaque entrée (`Enter`) et chaque sortie (`Exit`). Les coordonnées et les rayons sont des entiers bornés. Un simple contact avec le bord de la région compte comme une intersection.

## Installation

```sh
go get code.hybscloud.com/locus
```

Locus nécessite Go 1.27 ou une version ultérieure sous Linux 64 bits. Il utilise `iox` pour indiquer quand poursuivre la lecture ou réessayer, et `spin` pour espacer les tentatives d’écriture concurrentes. L’application déclenche les opérations et gère le temps, le réseau et ses propres règles.

## Opérations

Pour utiliser `Watch`, réservez au moins un emplacement avec `Config.Subscriptions`. Laissez ce champ à zéro si vous avez seulement besoin de mettre à jour des entités et d’interroger des instantanés.

Dans l’[exemple d’abonnement](examples/watch/main.go), un point situé sur le bord d’un disque se déplace d’une unité vers l’extérieur. L’instantané pris avant le déplacement et la liste initiale de l’abonnement contiennent tous deux le point. `Read` renvoie un événement `Exit` à la version du déplacement.

```sh
GOWORK=off go run code.hybscloud.com/locus/examples/watch
```

| API | Utilisation |
|-----|------|
| `New`, `Config`, `Bytes` | Créer un espace et consulter ses capacités et la mémoire réservée |
| `Point`, `Point3`, `Circle`, `Sphere`, `Rect`, `Box` | Construire une forme |
| `Shape.Bounds` | Lire les coordonnées minimale et maximale sur chaque axe |
| `Insert`, `Replace`, `Remove` | Ajouter, modifier ou supprimer une entité |
| `Snapshot`, `Lookup`, `Query`, `Next`, `Release` | Consulter une version de l’espace |
| `Watch`, `Initial`, `Region`, `Read` | Lister les membres initiaux, déplacer la région et lire les changements |
| `Close`, `Cancel` d'un abonnement | Fermer l’abonnement et finir de lire les événements, ou abandonner ceux qui restent |
| `Close`, `Settled` d'un espace | Fermer l’espace et vérifier si les ressources de lecture et d’écriture ont été libérées |

Conservez un instantané jusqu’à la fin de toutes les requêtes qui l’utilisent. Confiez chaque curseur et chaque abonnement à un seul propriétaire. D’autres goroutines peuvent modifier les entités en parallèle. `Batch.Through` indique la dernière version que l’abonnement a fini de lire. Pour fermer un abonnement tout en conservant les événements en attente, appelez `Close`, terminez `Initial`, puis appelez `Read` jusqu’à obtenir `nil`. Pour abandonner les événements en attente, appelez `Cancel`. La fermeture ne produit aucun événement `Exit`.

Traitez `dst[:batch.Count]` avant de vérifier l’erreur renvoyée par `Read`. `iox.ErrMore` indique qu’il reste du travail, même si l’appel n’a renvoyé aucun changement. `iox.ErrWouldBlock` indique que `Read` a atteint la version observée au début de l’appel. Ces deux erreurs et le `nil` final peuvent accompagner un lot de changements. `Next` et `Initial` renvoient aussi `nil` une fois la lecture terminée. Une écriture peut renvoyer `iox.ErrWouldBlock` si la capacité disponible est insuffisante. L’application fournit les tampons et décide quand réessayer. [Contrat de l’API](spec.md)

## Construction

Locus trie les entités par clé de Morton et conserve la boîte englobante de chaque sous-arbre. Pour mettre l’espace à jour, un écrivain copie la version courante, modifie la copie et la publie en une seule opération atomique de comparaison et d’échange à cohérence séquentielle. `New` réserve dès le départ quatre trames spatiales et les emplacements de lecture et d’écriture. Les opérations suivantes utilisent cette mémoire. Le coût d’une copie est proportionnel aux capacités configurées pour les entités et les abonnements. Avant de réutiliser un emplacement, il peut être nécessaire de vérifier quelles versions servent encore aux écrivains, aux instantanés et aux abonnements. Une requête peut parcourir toutes les entités. [Algorithme](formal/machine.md) · [Coûts en temps et en mémoire](formal/refine.md#resource-and-progress-bounds)

La progression sans verrou est garantie à l’échelle du système. Elle suppose que de la mémoire et des emplacements d’écriture sont disponibles, que les opérations atomiques progressent et que l’application respecte la durée de vie des ressources. Un appel donné peut devoir réessayer indéfiniment. Un abonnement en pause peut remplir l’historique. Une mise à jour peut alors renvoyer `iox.ErrWouldBlock` sans rien publier. La fermeture réutilise la trame courante.

## Tests

Exécutez les tests Go depuis la racine du dépôt Locus. Ils comparent la géométrie et l’historique des événements à des implémentations indépendantes, explorent les ordres possibles d’un petit ensemble d’opérations concurrentes, exécutent le détecteur de courses de données et vérifient les allocations au premier appel puis lors des appels suivants.

```sh
bash verify.sh go
```

Le [guide de mesure](bench.md) explique comment mesurer le débit et la latence.

## Licence

[MIT](LICENSE). ©2026 [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com)
