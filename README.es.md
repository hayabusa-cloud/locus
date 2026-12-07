# locus

[![Go Reference](https://pkg.go.dev/badge/code.hybscloud.com/locus.svg)](https://pkg.go.dev/code.hybscloud.com/locus)
[![Coverage](https://codecov.io/gh/hayabusa-cloud/locus/branch/main/graph/badge.svg)](https://codecov.io/gh/hayabusa-cloud/locus)
[![License](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)
[![Benchmarks](https://github.com/hayabusa-cloud/locus/actions/workflows/benchmarks.yml/badge.svg)](https://github.com/hayabusa-cloud/locus/actions/workflows/benchmarks.yml)

[English](README.md) | [简体中文](README.zh-CN.md) | [Español](README.es.md) | [日本語](README.ja.md) | [Français](README.fr.md)

Indexación espacial sin bloqueos y eventos de región para Go.

Locus indexa puntos, discos y rectángulos en dos dimensiones, y puntos, bolas y cajas en tres. Una instantánea permite consultar una versión mientras otros actualizan el espacio. Una suscripción enumera las entidades que intersectan la región al principio y luego informa de cada entrada (`Enter`) y salida (`Exit`). Las coordenadas y los radios son enteros de rango limitado. Tocar el borde de la región cuenta como intersección.

## Instalación

```sh
go get code.hybscloud.com/locus
```

Requiere Go 1.27 o posterior en Linux de 64 bits. Locus usa `iox` para indicar cuándo seguir leyendo o reintentar y `spin` para espaciar los reintentos cuando compiten varios escritores. La aplicación inicia las operaciones y se encarga del tiempo, la red y sus propias reglas.

## Operaciones

Para usar `Watch`, asigne a `Config.Subscriptions` un valor de al menos 1. Puede dejarlo en cero si solo necesita actualizar entidades y consultar instantáneas.

En el [ejemplo de suscripción](examples/watch/main.go), un punto en el borde de un disco se mueve una unidad hacia fuera. Tanto la instantánea anterior como la lista inicial de la suscripción incluyen el punto. `Read` devuelve un evento `Exit` con la versión del movimiento.

```sh
GOWORK=off go run code.hybscloud.com/locus/examples/watch
```

| API | Qué permite hacer |
|-----|-----------------|
| `New`, `Config`, `Bytes` | Crear un espacio y consultar su capacidad y la memoria reservada |
| `Point`, `Point3`, `Circle`, `Sphere`, `Rect`, `Box` | Construir una figura |
| `Shape.Bounds` | Obtener las coordenadas mínima y máxima de cada eje |
| `Insert`, `Replace`, `Remove` | Añadir, modificar o eliminar una entidad |
| `Snapshot`, `Lookup`, `Query`, `Next`, `Release` | Consultar una versión del espacio |
| `Watch`, `Initial`, `Region`, `Read` | Enumerar los miembros iniciales, mover la región y leer los cambios |
| `Close`, `Cancel` de una suscripción | Cerrar la suscripción y leer los cambios pendientes, o descartarlos |
| `Close`, `Settled` de un espacio | Cerrar el espacio y comprobar si se han liberado los recursos de lectura y escritura |

Conserve la instantánea hasta que terminen todas sus consultas. Asigne un único responsable a cada cursor y a cada suscripción. Otras goroutines pueden actualizar entidades al mismo tiempo. `Batch.Through` indica la última versión que la suscripción ha terminado de leer. Para cerrar una suscripción y conservar sus eventos pendientes, llame a `Close`, termine `Initial` y llame a `Read` hasta que devuelva `nil`. Para descartarlos, llame a `Cancel`. El cierre por sí solo no genera eventos `Exit`.

Procese `dst[:batch.Count]` antes de comprobar el error de `Read`. `iox.ErrMore` indica que queda trabajo, aunque la llamada no haya devuelto ningún cambio. `iox.ErrWouldBlock` indica que `Read` ha alcanzado la versión que vio al comenzar la llamada. Los dos errores y el `nil` final pueden acompañar a un lote con cambios. `Next` e `Initial` también devuelven `nil` al terminar. Una escritura puede devolver `iox.ErrWouldBlock` si no hay capacidad disponible. La aplicación proporciona los búferes y decide cuándo reintentar. [Contrato de la API](spec.md)

## Construcción

Locus ordena las entidades por su clave de Morton y guarda la caja que envuelve cada subárbol. El escritor copia la versión actual, modifica la copia y la publica con una sola operación de comparación e intercambio con consistencia secuencial. `New` reserva de antemano cuatro marcos espaciales y los espacios para los lectores y escritores. Las operaciones posteriores usan esa memoria. El coste de copiar un marco es proporcional a la capacidad configurada para entidades y suscripciones. Para reutilizarlo puede ser necesario comprobar qué versiones siguen usando los escritores, las instantáneas y las suscripciones. Una consulta puede visitar todas las entidades. [Algoritmo](formal/machine.md) · [Costes de tiempo y espacio](formal/refine.md#resource-and-progress-bounds)

La garantía de progreso sin bloqueos se aplica al conjunto del sistema. Requiere memoria y puestos de escritura disponibles, operaciones atómicas que progresen y que la aplicación respete la vida útil de cada recurso. Una llamada concreta puede reintentarse indefinidamente. Una suscripción en pausa puede llenar el historial. En ese caso, una actualización puede devolver `iox.ErrWouldBlock` sin publicar nada. El cierre reutiliza el marco actual.

## Pruebas

Ejecute las pruebas de Go desde la raíz del repositorio de Locus. Las pruebas comparan la geometría y el historial de eventos con implementaciones independientes, exploran los órdenes posibles de un conjunto pequeño de operaciones concurrentes, ejecutan el detector de carreras de datos y comprueban las asignaciones de memoria en el primer uso y en usos posteriores.

```sh
bash verify.sh go
```

La [guía de medición](bench.md) explica cómo medir el rendimiento y la latencia.

## Licencia

[MIT](LICENSE). ©2026 [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com)
