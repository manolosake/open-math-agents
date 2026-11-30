# Umbrales de correlación fotónica en Lean 4

El manuscrito demuestra los umbrales primero, segundo y penúltimo para cualquier número admisible de fotones y modos. También da un criterio explícito para más modos y reduce la conjetura general a dos modos físicos. El certificado cubre todos los umbrales si uno de los laboratorios tiene a lo sumo 64 fotones. [Guía del manuscrito](manuscrito/LEEME.md) · [Reproducción en inglés](REPRODUCIBILITY.txt)

## Repetir la verificación

En la carpeta que contiene `Umbral.lean`, ejecuta este comando en Terminal.

```sh
./verificar.sh
```

Lean vuelve a comprobar el archivo fuente en cada ejecución. Las líneas `depends on axioms` muestran las dependencias fundacionales de los teoremas. La última línea de una ejecución correcta dice `Verificación correcta para h = 1.`

En otra computadora con macOS o Linux, descomprime la carpeta y ejecuta el mismo comando. La primera ejecución necesita conexión, Git y Elan con Lake. El proyecto fija la versión de Lean y las revisiones de Mathlib y sus dependencias. [Instalación oficial de Lean](https://lean-lang.org/install/)

## Qué se demuestra

Sean $s\ge 2$ el número de modos y $m,k\ge 1$ los fotones de Alicia y Bob, respectivamente. Barber y Pirandola definen una prueba que acepta cuando el índice de correlación es al menos $h$. Para el primer umbral, $h=1$, la mayor magnitud de los autovalores de la prueba después de la transposición parcial coincide con su probabilidad de aceptación en el estado separable de referencia. Ambas cantidades valen

$$
1-\frac{\binom{s+m-2}{m}}{\binom{s+m+k-2}{m}}.
$$

El artículo de Barber y Pirandola formula la igualdad para todo $h$. Documenta los dos extremos $h=0$ y $h=\min(m,k)$. El primer umbral es intermedio cuando ambos laboratorios tienen al menos dos fotones. La guía del manuscrito documenta la revisión de antecedentes y sus límites. [Conjetura (O12) y reducción (O13)–(O15)](https://arxiv.org/html/2610.26783v2#A15.SS3)

## Cómo leer la prueba

1. **Un caso a mano.** Con dos modos y dos fotones en cada laboratorio, los tres autovalores son $5/6$, $1/6$ y $-2/3$. El mayor valor absoluto es $5/6$. La fórmula arroja $1-\binom{2}{2}/\binom{4}{2}=1-1/6=5/6$. Los teoremas `example_eigenvalues` y `two_modes_two_photons` comprueban esos cálculos.
2. **Todos los tamaños.** El teorema `complement_spectrum` evalúa exactamente cada autovalor del operador complementario mediante una identidad binomial. La sucesión resultante crece con el índice. El lema `endpoints` compara los dos extremos y `scalar_threshold_one` prueba que el índice cero alcanza el mayor valor absoluto del operador original.
3. **Correspondencia con las fórmulas del artículo.** El teorema `paper_h1` toma la suma espectral de (M5), (O14) y (O15), y la probabilidad $f_1(1)$ de (M6), escritas con los coeficientes y los factoriales descendentes originales. Demuestra la igualdad y la fórmula cerrada para todos los parámetros indicados. [Apéndice M](https://arxiv.org/html/2610.26783v2#A13)
4. **Aplicación al operador de fotones.** El teorema `operator_threshold_one` recibe un operador autoadjunto y la identificación explícita de su espectro, y deduce su norma. Para aplicarlo a $T_{s,m,k,1}^{\Gamma}$ se utiliza la descomposición de Barber y Pirandola y su identificación de $f_1(1)$ con la probabilidad del estado de referencia. Esas identificaciones físicas son resultados externos a este archivo. [Descomposición espectral](https://arxiv.org/html/2610.26783v2#A15.SS3) · [Lema M.2](https://arxiv.org/html/2610.26783v2#A13.SS1)

El archivo permite únicamente los tres axiomas estándar que aparecen en la salida de Lean, `propext`, `Classical.choice` y `Quot.sound`. Un marcador de prueba pendiente como `sorry` hace fallar la verificación.

## Demostración en papel

Escribe $t=s-2$, $N=t+m+k$, $A=N+1$ y $q=\min(m,k)$. Sea $\lambda_\ell$ el autovalor de la transpuesta parcial en la componente $\ell$ y pon $d_\ell=1-\lambda_\ell$. Para $0\le\ell\le q$, (O14) da el polinomio

$$
G_\ell(x)=(1-x)^\ell\sum_{i=0}^{q-\ell}\binom{m-\ell}{i}\binom{k-\ell}{i}x^i .
$$

Por (M5), $c_{1,j}(j!)^2=(-1)^{j-1}/\binom Nj$ para $1\le j\le q$. El término constante de $G_\ell$ es uno. Si $[x^j]$ denota el coeficiente de grado $j$, las dos observaciones dan

$$
d_\ell=\sum_{j=0}^q\frac{(-1)^j}{\binom Nj}[x^j]G_\ell(x).
$$

**Evaluación de la suma.** La integral beta da $1/\binom Nj=(N+1)\int_0^1 u^j(1-u)^{N-j}\,du$. Por tanto $d_\ell$ es la integral de $(N+1)(1-u)^N G_\ell(-u/(1-u))$ en $0<u<1$. Sustituye el polinomio y aplica la misma integral a cada término. Con $a=m-\ell$, $b=k-\ell$ y $D=N-\ell$ obtienes

$$
d_\ell=\frac{N+1}{D+1}\sum_{i=0}^{\min(a,b)}(-1)^i
       \binom{a}{i}\frac{\binom bi}{\binom Di}.
$$

Esta última suma vale $\binom{D-a}{b}/\binom Db$. Para verlo, marca $a$ de $D$ objetos y elige $b$ al azar sin reemplazo. La probabilidad de incluir $i$ objetos marcados previamente especificados es $\binom bi/\binom Di$. La fórmula de inclusión-exclusión da la suma anterior para la probabilidad de evitar los $a$ objetos. El cociente $\binom{D-a}{b}/\binom Db$ calcula esa misma probabilidad contando las elecciones permitidas. Al expandir los factoriales resulta

$$
d_\ell=\frac{A(t+m)!(t+k)!}{(A-\ell)!(t+\ell)!}.
$$

**Dónde se alcanza el máximo.** Para $\ell<q$, el cociente $d_{\ell+1}/d_\ell=(A-\ell)/(t+\ell+1)$ es mayor que uno. Por ello, $\max_\ell |1-d_\ell|$ se alcanza en un extremo. Por simetría podemos tomar $m\le k$, de modo que $q=m$. Los extremos satisfacen

$$
d_0=\frac{\binom{t+m}{m}}{\binom{t+m+k}{m}},\qquad
d_m-1=\frac{m}{t+k+1}.
$$

Como $k\ge1$, el denominador de $d_0$ es al menos $\binom{t+m+1}{m}$ y $d_0\le(t+1)/(t+m+1)$. Así,

$$
d_m-1=\frac{m}{t+k+1}\le\frac{m}{t+m+1}\le 1-d_0.
$$

El máximo es entonces $1-d_0=\lambda_0$. La componente $\ell=0$ tiene exactamente la suma de (M6) en $x=1$, que el lema M.2 identifica con la probabilidad de aceptación. Esto prueba la igualdad anunciada. En la verificación formal, una recurrencia de Pascal evalúa los mismos pesos que la integral beta. [Fórmulas del artículo](https://arxiv.org/html/2610.26783v2#A15.SS3)
