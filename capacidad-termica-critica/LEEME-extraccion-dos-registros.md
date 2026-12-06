# Extracción de dos pares correlacionados y paridades sucesivas

El PDF contiene la demostración de la frontera fidelidad–éxito para una familia con simetría ortogonal y su aplicación a los dos pares lógicos de una rama del código \([[4,2,2]]\). También demuestra una cota a exceso finito para las ramas saturadas de un protocolo de paridad secuencial con un número fijo de pares en memoria. La política puede usar toda su historia clásica y una LOCC terminal. La comparación con el borde se hace con la política fija. La conjetura cuadrática para LOCC general sigue abierta.

## Reproducción

- El verificador de Python 3.10 o posterior reconstruye con fracciones exactas el espectro del código, los núcleos en coordenadas de transposición parcial y ejemplos de árboles adaptativos, incluidos los que se usan para comparar los estados físicos a exceso finito. Requiere NumPy para el contraste con matrices complejas de dos proyecciones y filtros de prueba.
- Desde un proyecto de Mathlib para Lean 4.20, ejecuta el archivo Lean con el entorno de Lake, pasando la ruta completa al archivo. Lean verifica las identidades escalares y la desigualdad algebraica de los filtros. La demostración de los instrumentos y del teorema de memoria está escrita en el PDF.
- El archivo LaTeX se compila con Tectonic en un entorno con sus paquetes disponibles. El manifiesto contiene las sumas SHA-256 de los cinco archivos de trabajo.

    python3 verificar-extraccion-dos-registros.py
    shasum -a 256 -c SHA256-extraccion-dos-registros.txt
