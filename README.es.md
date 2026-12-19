# locus

[![Go Reference](https://pkg.go.dev/badge/code.hybscloud.com/locus.svg)](https://pkg.go.dev/code.hybscloud.com/locus)
[![Coverage](https://codecov.io/gh/hayabusa-cloud/locus/branch/main/graph/badge.svg)](https://codecov.io/gh/hayabusa-cloud/locus)
[![License](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)
[![Benchmarks](https://github.com/hayabusa-cloud/locus/actions/workflows/benchmarks.yml/badge.svg)](https://github.com/hayabusa-cloud/locus/actions/workflows/benchmarks.yml)

[English](README.md) | [简体中文](README.zh-CN.md) | [Español](README.es.md) | [日本語](README.ja.md) | [Français](README.fr.md)

Indexación espacial sin bloqueos y eventos de región para Go.

## Descripción general

El paquete locus es una biblioteca de Go para consultar un espacio de dos o tres dimensiones y seguir las entradas y salidas de entidades en una región. Cada entidad tiene un ID y una figura. Pertenece a la región si su figura y la región tienen al menos un punto en común.

Una instantánea permite hacer varias consultas sobre la misma versión mientras otras goroutines actualizan el espacio. Entre dos instantáneas, una entidad puede entrar en una región en una actualización y salir en la siguiente.

Para observar ambos cambios, inicie una suscripción con `Watch`. En una sola operación atómica, la suscripción registra la versión inicial y empieza a seguir los cambios. Así, aunque una entidad entre o salga mientras se lee la lista inicial, el evento `Enter` o `Exit` correspondiente se puede leer después.

## Instalación

```sh
go get code.hybscloud.com/locus
```

El paquete locus requiere Go 1.27 o posterior en Linux de 64 bits. Usa `iox` para indicar cuándo continuar o reintentar y `spin` para espaciar los reintentos cuando compiten varios escritores. La aplicación inicia las operaciones y gestiona el tiempo, la red y sus propias reglas.

## Figuras y regiones

En dos dimensiones puede usar puntos, discos y rectángulos. En tres, puntos, bolas y cajas. Elija una unidad común para las coordenadas y los radios. Los constructores aceptan coordenadas enteras entre `-locus.Limit` y `locus.Limit` y radios enteros entre cero y `locus.Limit`.

El borde de un disco también forma parte de él. Use `Intersects` para comprobar directamente si dos figuras tienen algún punto en común.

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

## Operaciones sobre el espacio

Indique la dimensión y las capacidades al llamar a `locus.New`. Reserve al menos un espacio para una entidad, otro para una instantánea y otro para un escritor. Asigne a `Config.Subscriptions` el número de suscripciones simultáneas que necesita. Puede dejarlo en cero si solo va a actualizar entidades y consultar instantáneas.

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

`Replace` conserva el ID de la entidad. Tras eliminarla con `Remove`, una nueva entidad recibe un ID distinto aunque ocupe la misma posición.

### Un punto sale del disco

El [ejemplo de suscripción](examples/watch/main.go) inserta el punto `(10, 0)`, abre una suscripción al disco anterior y toma una instantánea. Antes de leer los resultados, mueve el punto a `(11, 0)`.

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

Tanto `Initial` como la consulta de la instantánea encuentran el punto en la versión 3. Aunque la aplicación ya ha cerrado la suscripción cuando llama a `Read`, recibe el evento `Exit` de la versión 4. El cierre en la versión 5 no genera salidas adicionales.

### Lectura por lotes

Pase a `Next`, `Initial` y `Read` un búfer no vacío y un límite de visitas positivo. El búfer limita el número de resultados y el límite de visitas determina cuánto se examina del índice o del historial en cada llamada. Una visita puede no generar ningún resultado.

En una consulta de instantánea, procese `dst[:n]` después de cada llamada a `Next`. En el [ejemplo de ocupación](example_test.go), la primera llamada visita la raíz del árbol y devuelve `(0, iox.ErrMore)`. La segunda encuentra una coincidencia y vuelve a devolver `iox.ErrMore`. Si solo necesita saber si la región está ocupada, puede detenerse ahí. Llame a `Release` cuando termine el último lector de la instantánea.

Asigne un único responsable a cada cursor y a cada suscripción. Recoja `dst[:n]` en cada llamada a `Initial`, incluida la que devuelve `nil`, antes de llamar a `Read`. A continuación, procese `dst[:batch.Count]` antes de comprobar el error de `Read`. Cualquiera de los tres resultados siguientes puede acompañar a un lote con cambios.

| Resultado | Paso siguiente |
|---|---|
| `iox.ErrMore` | Reanude la misma operación aunque no haya devuelto resultados. |
| `iox.ErrWouldBlock` | `Read` ha alcanzado la versión que observó al comenzar la llamada. Vuelva a leer cuando haya más actualizaciones. |
| `nil` | `Next` o `Initial` ha terminado. En el caso de `Read`, la suscripción ha alcanzado la versión de cierre `Batch.Closed` y ha liberado su plaza. |

### Una versión en dos lecturas

La suscripción informa de las entradas y salidas de la región. Un punto que se desplaza dentro de la región no genera eventos. Una sola llamada a `Region` puede hacer que varios puntos entren a la vez.

En el [ejemplo de los dos puntos](example_test.go), la región se amplía en la versión 5 y pasa a incluir ambos puntos. En el búfer solo cabe un cambio.

| Llamada a `Read` | Evento | `Change.Version` | `Batch.Through` | Resultado |
|---|---|---|---|---|
| 1 | `Enter` | 5 | 4 | `iox.ErrMore` |
| 2 | `Enter` | 5 | 5 | `iox.ErrWouldBlock` |

`Batch.Through` indica la última versión que la suscripción ha terminado de comprobar. Como los dos puntos entraron a la vez, espere a que `Through` llegue a 5 antes de publicar la nueva lista de miembros. Incluso una versión sin eventos puede hacer avanzar `Through`.

Para conservar los eventos pendientes, llame a `Close`, termine `Initial` y llame a `Read` hasta que devuelva `nil`. En la última lectura, `Batch.Through` indica la versión inmediatamente anterior a `Batch.Closed`. Para descartar los eventos sin leer, llame a `Cancel`. [Contrato de la API](spec.md)

## Almacenamiento y progreso

`New` reserva cuatro bloques de memoria, cada uno con capacidad para una copia completa del índice espacial. También reserva los recursos de lectura y escritura configurados. Las operaciones posteriores reutilizan esa memoria. El paquete locus ordena las figuras por la clave de Morton de sus centros. Cada subárbol tiene una caja envolvente que permite omitir ramas enteras durante una consulta. En el peor caso se visitan todas las entidades.

Para actualizar el índice, un escritor copia el bloque actual, modifica la copia y la publica con una sola operación de comparación e intercambio con consistencia secuencial. El tiempo de copia es proporcional a la capacidad configurada para entidades y suscripciones. Para reutilizar un bloque puede ser necesario comprobar cuáles siguen usando los escritores, las instantáneas y las suscripciones. [Algoritmo](formal/machine.md) · [Costes de tiempo y espacio](formal/refine.md#resource-and-progress-bounds)

En las actualizaciones y la obtención de instantáneas, la garantía de progreso sin bloqueos se aplica al conjunto del sistema. Requiere memoria y plazas de escritura disponibles, operaciones atómicas que progresen y que la aplicación respete la vida útil de cada recurso. Una llamada concreta puede reintentarse indefinidamente.

Una suscripción en pausa puede retener tanto historial que impida otra actualización. Si una escritura devuelve `iox.ErrWouldBlock`, no ha publicado nada. Avanzar en la lectura de una suscripción o liberar una instantánea puede dejar un bloque disponible. Con una plaza de escritura libre, se puede cerrar el espacio o una suscripción reutilizando el bloque actual.

## Pruebas

Ejecute las pruebas de Go desde la raíz del repositorio de locus. Las pruebas comparan la geometría y el historial de eventos con implementaciones independientes, exploran los órdenes posibles de un conjunto pequeño de operaciones concurrentes, ejecutan el detector de carreras de datos y comprueban las asignaciones de memoria en el primer uso y en usos posteriores.

```sh
bash verify.sh go
```

La [guía de medición](bench.md) explica cómo medir el rendimiento y la latencia.

## Licencia

[MIT](LICENSE). ©2026 [Hayabusa Cloud Co., Ltd.](https://code.hybscloud.com)
