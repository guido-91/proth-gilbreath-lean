# Proth–Gilbreath en Lean 4 + Mathlib

**English summary.** A Lean 4 + Mathlib formalization (no `sorry`; axioms `propext`,
`Classical.choice`, `Quot.sound` only) of the deterministic criterion of
Chase–Hunter–Tao for Gilbreath's conjecture (Theorem 1.6 of arXiv:2607.08712, with
C₁ = 17 and a repaired Lemma 5.7). It also contains a verified reduction of
Gilbreath's conjecture to one explicit hypothesis on the primes: that the
two-valued ({0, d}, d ≥ 2) windows of length k in the array of halved prime gaps
number O(s²/2^k). The hypothesis holds numerically up to 10⁸ with a wide margin.
It remains open, blocked by the parity barrier of sieve methods.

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

## Qué es nuevo

La absorción lineal está implícita en el Lema 3.13 del artículo (torres alcanzadas).
El argumento en el modelo aleatorio corresponde a su Lema 3.11 y su Teorema 1.3.
Lo propio de este trabajo:

- la formalización completa del Teorema 1.6, con la reparación del Lema 5.7;
- el intercambio explícito «condición (iii) a toda profundidad ⇒ costo lineal ⇒ la
  condición (i) desaparece»;
- la cadena de reducciones verificada hasta la forma de densidad;
- la identidad de paridad con los primos módulo 4;
- las mediciones hasta 10⁸.

## Créditos

Guido coordinó el proyecto. La formalización y la verificación las hizo Claude
(Anthropic); la bibliografía, el laboratorio a gran escala y las propuestas de las
Partes 11, 12 y 14 son de Gemini (Google). Referencia principal: Z. Chase, Z. Hunter
y T. Tao, arXiv:2607.08712 (2026).
