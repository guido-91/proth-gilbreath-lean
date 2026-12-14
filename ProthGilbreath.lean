import ProthGilbreath.Basico
import ProthGilbreath.Primos
import ProthGilbreath.Brechas
import ProthGilbreath.F2
import ProthGilbreath.CHT.Enunciado
import ProthGilbreath.CHT.Seccion3
import ProthGilbreath.CHT.Seccion5
import ProthGilbreath.CHT.Cierre
import ProthGilbreath.Ejemplo
import ProthGilbreath.FilaUno
import ProthGilbreath.Erosion
import ProthGilbreath.FilaDos
import ProthGilbreath.Clusters
import ProthGilbreath.Absorcion
import ProthGilbreath.PasoUnitario
import ProthGilbreath.ConjeturaX
import ProthGilbreath.Densidad
import ProthGilbreath.AbsorcionLocal

/-
╔══════════════════════════════════════════════════════════════════════════╗
║  PROTH–GILBREATH EN LEAN 4 + MATHLIB 4 — archivo raíz (módulos)          ║
╚══════════════════════════════════════════════════════════════════════════╝

  Contenido
    Parte 0. Definiciones base (absDiff, diffList, diffIter, ZeroOrTwo)
    Parte 1. Lema de preservación: "1 seguido de 0s y 2s" se conserva
    Parte 2. Primos computables, Conjetura de Gilbreath y caso base n = 10
    Parte 3. Lema de las brechas (enunciados)
    Parte 4. El "lema soñado" y su refutación
    Parte 5. El régimen {0,2} es un sistema lineal sobre 𝔽₂
    Parte 6. Criterio determinista de Chase–Hunter–Tao y reducción final
    Parte 7. Prueba completa del Teorema 1.6: Lemas 3.7, 3.8, 3.13, 5.1, 5.2,
             Prop. 5.3, Def. 5.4, Lemas 5.5, 5.7, 5.8 y Sección 5.4
    Parte 8. Ejemplo explícito que cumple todas las hipótesis (no vacuidad)
    Parte 9. Fila 1 del axioma (ii): el lema del primorial
    Parte 10. Diagonales de ceros y erosión del borde de un pico
    Parte 11. Fila 2 del axioma (ii): resultados parciales (propuesta de Gemini)
    Parte 12. Hipótesis de clústeres de exceso (propuesta de Gemini)
    Parte 13. Absorción lineal: camino de ascenso y bloques bivaluados
    Parte 14. Paso unitario y separación (Lema 3.11 de CHT; propuesta de Gemini)
    Parte 15. Conjetura X: puente, fila 0 y paridad módulo 4
    Parte 16. El teorema que falta: densidad de bloques bivaluados
    Parte 17. Absorción lineal local: la hipótesis sólo en las filas de arriba

  Estado: SIN `sorry`. Todo el archivo está demostrado, incluido el
  Teorema 1.6 de Chase–Hunter–Tao (`cht_deterministic_criterion`, Parte 7.11,
  con la constante explícita `C₁ = 17`). El problema abierto no es un `sorry`:
  es la hipótesis explícita `HalfGapsSatisfyCHT` de `gilbreath_reduction`.

  Notas importantes
    * El lema de preservación exige longitud ≥ 2: `diffList [1] = []`.
    * `Nat.nthPrime` no existe en Mathlib y `Nat.nth Nat.Prime` es
      `noncomputable`; por eso `firstNPrimes` usa una búsqueda con combustible.
    * `BoundedPrimeGaps` (versión literal) es FALSA: ver `not_boundedPrimeGaps`.
    * La Parte 6 enuncia el Teorema 1.6 de Chase–Hunter–Tao (arXiv:2607.08712)
      y demuestra que, junto con una verificación finita y una hipótesis
      aritmética sobre las brechas impares divididas por 2, implica la
      conjetura. La Parte 7 lo demuestra. Diferencias con el texto: el
      Lema 5.7 se enuncia con la cota `|Δj| ≤ L` (la del artículo no se sigue
      de su prueba), las constantes del Lema 5.8 son `17·4^M·L` y `3·2^M·L`,
      y en (1.6) se usa la lectura entera `2·R_M + 2 ≤ N − N'`.

  Uso: en la carpeta del proyecto, `lake build` (o `compilar.bat`) compila
  los módulos de `ProthGilbreath/` y este archivo raíz. En VS Code, abrir la
  carpeta del proyecto con la extensión oficial de Lean 4.
-/

/-!
  Estructura en módulos (cada uno importa al anterior):
    Basico
    Primos
    Brechas
    F2
    CHT.Enunciado
    CHT.Seccion3
    CHT.Seccion5
    CHT.Cierre
    Ejemplo
    FilaUno
    Erosion
    FilaDos
    Clusters
    Absorcion
    PasoUnitario
    ConjeturaX
    Densidad
    AbsorcionLocal
  Este archivo raíz importa todos y contiene la auditoría de axiomas.
-/

namespace ProthGilbreath

/-! ═══════════════════════════════════════════════════════════════════════
    # Auditoría de axiomas (los resultados demostrados no usan `sorryAx`)
    ═══════════════════════════════════════════════════════════════════════ -/

#print axioms gilbreath_iterate
#print axioms gilbreath_base_case_10
#print axioms not_boundedPrimeGaps
#print axioms xorList_add
#print axioms gilbreathRow_parity
#print axioms gilbreath_from_bounded_gaps'
#print axioms valuedIn_diffList
#print axioms gilbreath_from_cht
#print axioms blockIn_descendant
#print axioms parentage
#print axioms attained_tower
#print axioms inductive_claim
#print axioms coarse_monotonicity
#print axioms locate_large_triangle
#print axioms good_unique
#print axioms good_parent
#print axioms good_descendant
#print axioms good_cover
#print axioms upward_left
#print axioms upward_right
#print axioms good_small_or_huge
#print axioms cht_deterministic_criterion
#print axioms gilbreath_reduction
#print axioms cht_criterion_17
#print axioms Ejemplo.ex_hypotheses
#print axioms Ejemplo.cht_hypotheses_satisfiable
#print axioms ap_dvd_diff
#print axioms halfGaps_row1_zero_run
#print axioms diag_zero_row
#print axioms spike_left_edge_absorbed
#print axioms linear_absorption
#print axioms gilbreath_of_linear_absorption
#print axioms not_both_in_twoValued_of_unit_step
#print axioms gilbreath_of_size_and_X
#print axioms halfGaps_row0_twoValued_dvd
#print axioms arr_halfGaps_mod_two
#print axioms even_twoValued_block_parity
#print axioms twoValuedBlockBound_of_density
#print axioms gilbreath_of_block_density
#print axioms linear_absorption_local
#print axioms gilbreath_of_local_absorption
#print axioms halfGaps_row0_twoValued_bound_log
#print axioms halfGaps_row2_zero_run_dvd
#print axioms noLargeInitialValues_iff_clusteredExcess_nil
#print axioms row2_large_step_bound_log
#print axioms primorial_dvd_of_row1_zero_run
#print axioms row1_zero_run_bound
#print axioms row1_zero_run_bound_log

end ProthGilbreath
