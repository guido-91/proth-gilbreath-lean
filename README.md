# Proth–Gilbreath en Lean 4 + Mathlib

**English summary.** A Lean 4 + Mathlib formalization (no `sorry`; axioms `propext`,
`Classical.choice`, `Quot.sound` only) of the deterministic criterion of
Chase–Hunter–Tao for Gilbreath's conjecture (Theorem 1.6 of arXiv:2607.08712, with
C₁ = 17 and a repaired Lemma 5.7). It also contains a verified reduction of
Gilbreath's conjecture to one explicit hypothesis on the primes: that the
two-valued ({0, d}, d ≥ 2) windows of length k in the array of halved prime gaps
number O(s²/2^k). The hypothesis holds numerically up to 10⁸ with a wide margin.
It remains open: even its simplest case would require
control of primes in intervals shorter than √x, beyond what the Riemann
Hypothesis gives. The project is closed (December 2026).

## Qué demuestra

1. **Criterio de Chase–Hunter–Tao** (`cht_deterministic_criterion`, `cht_criterion_17`).
   Si los datos cumplen las condiciones (i)–(iii) y (1.6)–(1.8) del artículo, el vértice
   inferior del triángulo de diferencias absolutas vale 0 o 1.
2. **Absorción lineal** (`linear_absorption`). Supongamos que los datos son ≤ H y que
   todo tramo de una fila con valores en {0, d} (d ≥ 2) mide ≤ B. Entonces todas las
   filas desde B·(H − 1) están en {0, 1}.
3. **Reducciones de la conjetura de Gilbreath**, todas con su hipótesis explícita:
   - `gilbreath_reduction`: condiciones de Chase–Hunter–Tao para los semihuecos.
   - `gilbreath_of_linear_absorption`: B_s·(H_s − 1) ≤ s − 1 para s > 40.
   - `gilbreath_of_size_and_X`: cota de tamaño + B_s ≤ C·log₂ s.
   - `gilbreath_of_block_density`: ventanas bivaluadas de largo k ≤ C·s^e·(Q/R)^k
     + tamaño + tramo finito. Es la forma más concreta del teorema que falta.
   - `gilbreath_of_local_absorption`: la cota de bloques pedida solo en las filas
     i ≤ B·(H − 1) (`linear_absorption_local`). Hasta 10⁸ esa franja llega a la
     fila 2.725 de un triángulo de ~5,8 millones de filas.
4. **Resultados sin hipótesis sobre los primos:**
   - filas 0, 1 y 2: bloques ⇒ primos en progresión aritmética ⇒ primorial;
   - identidad de paridad con los primos módulo 4 (`arr_halfGaps_mod_two`);
   - paso unitario (`not_both_in_twoValued_of_unit_step`);
   - ejemplo que cumple todas las hipótesis del criterio (`Ejemplo.ex_hypotheses`).

Las hipótesis abiertas son definiciones (`def … : Prop`) que aparecen como
argumentos de los teoremas; nunca se usan `axiom`.

## Cómo compilar

Requisitos: [elan](https://github.com/leanprover/elan) (instala Lean 4.24.0 según `lean-toolchain`).

```
lake exe cache get   # baja Mathlib v4.24.0 ya compilado
lake build           # compila el proyecto
```

Al final de la compilación aparece la auditoría `#print axioms` de los teoremas
principales: todos dependen solo de `propext`, `Classical.choice` y `Quot.sound`.

## Estructura

| Archivo | Contenido |
| --- | --- |
| `ProthGilbreath.lean` | Archivo raíz: importa los módulos y corre la auditoría de axiomas |
| `ProthGilbreath/Basico.lean` … `F2.lean` | Partes 0–5: definiciones, primos, brechas, régimen {0, 2} |
| `ProthGilbreath/CHT/*.lean` | Partes 6–7: enunciado y prueba del Teorema 1.6 |
| `ProthGilbreath/Ejemplo.lean` | Parte 8: no vacuidad |
| `ProthGilbreath/FilaUno.lean`, `FilaDos.lean` | Partes 9 y 11: filas 1 y 2 |
| `ProthGilbreath/Erosion.lean`, `Clusters.lean` | Partes 10 y 12 |
| `ProthGilbreath/Absorcion.lean` | Parte 13: absorción lineal |
| `ProthGilbreath/PasoUnitario.lean` | Parte 14: paso unitario (Lema 3.11 de CHT) |
| `ProthGilbreath/ConjeturaX.lean` | Parte 15: puente, fila 0, paridad módulo 4 |
| `ProthGilbreath/Densidad.lean` | Parte 16: densidad de bloques, el teorema que falta |
| `ProthGilbreath/AbsorcionLocal.lean` | Parte 17: absorción local, la hipótesis solo en las filas de arriba |
| `laboratorio/*.py` | Scripts de laboratorio (Python 3 + NumPy; los de gran escala, también gcc) |

Los scripts de `laboratorio/` se corren desde esa carpeta:

- `twoval.py`, `growth.py`: B_s y H_s;
- `k0.py`: umbral de la reducción;
- `testcrit.py`: contraste de `linear_absorption`;
- `dens.py`, `dens2.py`, `dens3.py`: cota de densidad;
- `lab3.py`, `lab3b.py`: absorción de picos y clústeres;
- `lab_extension_prob_1e8.py` (de Gemini): probabilidad de extensión por fila;
- `lab_gran_escala_1e9.py` (de Gemini) y `verifica_gran_escala.py` (verificación independiente): datos hasta 2·10⁹. Requieren gcc.

## Datos

| s (semihuecos) | H_s | B_s | B_s·(H_s − 1) | Fila de colapso D_s |
| --- | --- | --- | --- | --- |
| 1.000 | 17 | 12 | 192 | |
| 1.000.000 | 77 | 22 | 1.672 | |
| 5.761.453 (primos < 10⁸) | 110 | 25 | 2.725 | 174 |
| 50.847.532 (primos < 10⁹) | 141 | 30 | 4.200 | 247 |
| 98.222.285 (primos < 2·10⁹) | 146 | 30 | 4.350 | 274 |

El bloque récord hasta 2·10⁹ está en la fila 55 (12 doses y 18 ceros, columna
49.829.830). La fila de colapso crece como ≈ 0,8·(ln s)², unas 1,75 veces H_s.
La cantidad de ventanas bivaluadas de largo k es ≈ C·s·2^(−k), con C entre 12 y 13
para s = 10⁷ y 5·10⁷.

## Qué es nuevo y qué no

La matemática de fondo es de Chase, Hunter y Tao. La absorción lineal está implícita
en el Lema 3.13 del artículo (torres alcanzadas); el paso unitario es su Lema 3.11;
el argumento en el modelo aleatorio es su Teorema 1.3. Las reducciones de las
Partes 13 a 17 son reformulaciones verificadas de la misma idea: dejan una hipótesis
más limpia, no más fácil. Los lemas de las filas 0 a 2 y la identidad de paridad son
elementales.

Lo propio de este trabajo:

- la verificación formal completa del Teorema 1.6, sin `sorry`, con C₁ = 17 explícita;
- un hueco en el enunciado del Lema 5.7 (la cota j_l(p) ≤ j_l(p′) no se sigue de la
  prueba), reparado con |j_l(p′) − j_l(p)| ≤ L, y varias erratas;
- un ejemplo verificado que cumple todas las hipótesis del criterio;
- la cadena de reducciones verificada, que elimina la condición (i);
- mediciones de bloques bivaluados, densidad y fila de colapso hasta 2·10⁹.

## Estado final (diciembre de 2026)

El proyecto está cerrado. La conjetura queda reducida, con todo verificado, a una
cota para los bloques bivaluados del triángulo de semihuecos. Esa cota no está al
alcance de los métodos actuales:

- **Alcanza con una cota polinomial.** La reducción pide B_s·(H_s − 1) ≤ s − 1.
  Como H_s ≤ s^0,525 (Baker–Harman–Pintz), bastaría con bloques de largo ≤ s^0,47.
- **Aun así exige controlar primos en intervalos más cortos que √x.** Por la
  identidad de paridad, un bloque con d par obliga a que los restos módulo 4 de los
  primos sean periódicos a lo largo del bloque. Ya el caso más simple (una racha de
  primos consecutivos en la misma clase) requiere primos de las dos clases en todo
  intervalo [x, x + x^θ] con θ < 1/2. Ni la Hipótesis de Riemann da eso (θ = 1/2 + ε).
- **La forma de la conjetura lo impone.** Una perturbación cerca del primo p_n
  llega a la primera columna en la fila n; la conjetura pide que todas se absorban
  antes. Es una afirmación sobre la distribución local de los primos en todas
  partes. Los resultados conocidos son en promedio («casi todo x»), de existencia
  («infinitas veces») o cotas de brechas, y ninguno alcanza.
- **La admisibilidad tiene techo.** Las congruencias módulo primos chicos permiten
  bloques de la fila 1 de largo ~4H (13 para H = 5, 82 para H = 21), mientras que el
  récord real de esa fila es 11 desde el primo 541 hasta 2·10⁹.

Si aparece una idea nueva sobre los primos, el repositorio se puede retomar desde
`gilbreath_of_local_absorption` (Parte 17), que es la forma más localizada de la
hipótesis.

## Créditos

Guido coordinó el proyecto. La formalización y la verificación las hizo Claude
(Anthropic); la bibliografía, el laboratorio a gran escala y las propuestas de las
Partes 11, 12 y 14 son de Gemini (Google). Referencia principal: Z. Chase, Z. Hunter
y T. Tao, arXiv:2607.08712 (2026).

## Licencia

Apache 2.0 (ver `LICENSE`), la misma que Mathlib.
