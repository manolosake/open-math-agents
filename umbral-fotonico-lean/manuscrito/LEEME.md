# Una nota sobre umbrales de correlación fotónica

El [manuscrito en inglés](thresholds.pdf) contiene los enunciados y las demostraciones. La firma es Manuel Alejandro Ponce Martínez, investigador independiente, con el correo de contacto manolosake@gmail.com. La [fuente LaTeX](thresholds.tex) se puede editar.

## Qué problema aborda

Alicia tiene $m$ fotones y Bob tiene $k$, cada uno en $s$ modos. Una prueba acepta cuando el índice de correlación alcanza un umbral $h$. La conjetura de Barber y Pirandola propone que la norma del operador de esa prueba, después de transponer la parte de Bob, coincide exactamente con la probabilidad de aceptación en un estado separable concreto. Para calcular la norma basta tomar el mayor valor absoluto de una lista de autovalores. [Conjetura (O12)](https://arxiv.org/html/2610.26783v2#A15.SS3)

| Resultado del borrador | Cobertura | Tipo de prueba |
| --- | --- | --- |
| Primer umbral | $h=1$ para todos los tamaños admisibles | Demostración escrita y verificación en Lean de las sumas originales |
| Segundo umbral | $h=2$ para todos los tamaños admisibles | Prueba escrita mediante un núcleo simétrico. Lean verifica que el valor absoluto de la expresión binomial factorizada nunca supera uno |
| Componentes espectrales de los extremos | Para cada $h$, las etiquetas admisibles $0,1,2,q-1,q$, donde $q=\min(m,k)$ | Simetría y regla de suma del espín con un espín $1/2$ |
| Algunas componentes centrales en dos modos | Incluye $m=k=t^3$, $h=\ell=t$ para todo entero $t$ suficientemente grande | Dos desigualdades explícitas acotan una suma alternante por sus dos primeras sumas parciales |
| Penúltimo umbral | $h=\min(m,k)-1$ si $\min(m,k)\ge2$ | Demostración escrita y verificación en Lean de la desigualdad escalar normalizada |
| Reducción a $s=2$ | Todo umbral y cualquier número de modos | Recurrencia entre operadores. Lean comprueba la identidad de coeficientes, la desigualdad de normas de una combinación y la inducción |
| Número de modos suficientemente grande | Para cualquier $m,k,h$ interior fijo, condición explícita en la sección sobre muchos modos | Demostración por conteo y estimación de una suma finita |
| Todos los umbrales si $\min(m,k)\le64$ | Todos los $s\ge2$, sin cota superior para el mayor de $m,k$ | Interpolación de Newton y verificación exacta de 8.831.680 coeficientes enteros en Python |

El límite de 64 es el alcance del certificado de Newton. El segundo umbral también queda demostrado cuando ambos laboratorios superan ese límite. Para completar la conjetura basta acotar las etiquetas $3\le\ell\le q-2$ en dos modos, para $q\ge65$ y $3\le h\le q-2$.

## Reproducir la verificación

Desde la carpeta que contiene `Umbral.lean`, ejecuta lo siguiente.

```sh
./verificar.sh --articulo
```

La última línea de una ejecución completa es `Verificación del suplemento completada.`. Lean 4.20.0 y Mathlib verifican los enunciados descritos arriba. Python 3.8 o superior ejecuta el certificado con enteros y fracciones de la biblioteca estándar. Para ejecutar únicamente el certificado y las comprobaciones de matrices usa `python3 manuscrito/verificacion_exacta.py` desde la raíz. Para recompilar el PDF con Tectonic usa `tectonic thresholds.tex` desde la carpeta `manuscrito`.

El cálculo hace 3.780 comparaciones directas, construye 20 proyectores desde la base de ocupación y verifica 310 columnas de la recurrencia. La fórmula auxiliar simétrica coincide con el espectro calculado directamente en 7.136 comparaciones. También se verifican 2.628 recurrencias por etiqueta y los 273 autovalores de cuatro sectores físicos con más de 64 fotones por laboratorio en el segundo umbral. En el certificado de Newton, cada uno de los 178.880 polinomios se evalúa de nuevo fuera de la malla de interpolación con una recurrencia distinta. [Guía de reproducción](../REPRODUCIBILITY.txt)

## Figura del artículo

La figura 1 contiene los cinco autovalores para dos modos, cuatro fotones por laboratorio y umbral 2. El archivo [de datos](figure1.csv) guarda las fracciones exactas, incluida la probabilidad de referencia 31/35. La [fuente de la figura](figure1-source.tex) usa esos datos directamente y el verificador los contrasta con el cálculo espectral. El PDF del artículo se compila con la figura vectorial en la misma carpeta. El [texto alternativo en inglés](figure-alt.txt) acompaña el envío a la revista.

## Comprobación bibliográfica del 28 de noviembre de 2026

Se revisaron la versión más reciente del preprint de origen, sus antecedentes de sectores fotónicos y artículos sobre la transposición parcial bajo simetría de espín. Las búsquedas incluyeron el identificador y el título del preprint, términos ingleses para umbral intermedio, norma finita y proyector de correlación, y formulaciones mediante momento angular, proyectores de espín y símbolos $6j$.

| Fuente primaria | Relación con la nota |
| --- | --- |
| Barber y Pirandola (2026), versión 2 | El apéndice O.3 formula la igualdad general, establece los extremos y da la suma espectral para los umbrales intermedios. El apéndice M permite comprimir a dos modos manteniendo los coeficientes del sector original. La recurrencia de la sección 3 de la nota pasa a los coeficientes físicos del sector con un modo menos. [Apéndices M y O](https://arxiv.org/html/2610.26783v2#A13) |
| Castellano, Grinko, Boreiri, Brunner y Pauwels (2026) | Su teorema 7 da los autovalores y multiplicidades del operador de momentos de Haar parcialmente transpuesto. Identifica el espectro del estado de referencia. En dos modos, su ecuación (79), multiplicada por $m+k+1$, también da cada autovalor de $I-T_1^\Gamma$. La sección 4 explica la equivalencia con el proyector simétrico y compara los dos extremos para obtener la norma. [Teorema 7 y ecuación (79)](https://arxiv.org/html/2602.13099v3#A3.SS2) |
| Pirandola (2026) | El apéndice C desarrolla los sectores fotónicos y el estado de comparación usados en el trabajo posterior. [Apéndice C](https://arxiv.org/html/2610.08786v2#A3) |
| Schliemann y Breuer (2005) | Analizan el espectro de la transposición parcial en sistemas con simetría de espín. La equivalencia de dos modos con un problema de espines hace relevante revisar esta literatura al valorar posibles antecedentes implícitos. [Schliemann](https://doi.org/10.1103/PhysRevA.72.012307) · [Breuer](https://doi.org/10.1103/PhysRevA.71.062330) |

En estas fuentes y en las búsquedas de trabajos posteriores no localicé una demostración previa de la reducción entre números físicos de modos ni del resultado de todos los umbrales con un laboratorio acotado a 64 fotones. La prioridad sigue abierta a una lectura especializada, en particular para resultados equivalentes en teoría de representaciones. Los espectros ya conocidos y la pregunta de maximalidad se atribuyen por separado en el manuscrito.

## Preparación de un envío

El manuscrito incluye la afiliación y la declaración de conflictos confirmadas por el autor, sus contribuciones, la disponibilidad de los datos y el uso de OpenAI Codex en los argumentos, el código y la redacción. Para arXiv, el paquete de fuentes tiene una única entrada LaTeX en la raíz y el material reproducible en la carpeta anc. Para la revista, el PDF, el suplemento autónomo y el texto alternativo son archivos separados. La decisión de enviar corresponde al autor después de leer la versión final. [Instrucciones de AIP](https://pubs.aip.org/pages/author-instructions/) · [Política de IA de AIP](https://publishing.aip.org/resources/researchers/policies-and-ethics/ai-policy/)
