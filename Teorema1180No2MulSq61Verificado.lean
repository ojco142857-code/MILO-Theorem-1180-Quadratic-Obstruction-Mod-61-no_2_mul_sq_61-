import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic
import Teorema1180No2MulSq61

namespace MILO.Teorema1180

open CuadradosMagicos3x3.Nivel3.Seccion8_83

/-!
# Teorema #1180 de MILO (`no_2_mul_sq_61`) — Verificación ampliada

Contiene cinco motores estructurales y el Teorema Maestro alrededor de `no_2_mul_sq_61`
(Sección `8.83`, `FORMAL_N3/EscaleraSuperiorYMod289_61_8_83.lean`, líneas 39–54):

1. `criterio_euler_y_raiz_primitiva_2_mod61`: criterio de Euler `2^30 = -1 (mod 61)`,
   no-cuadraticidad `¬ IsSquare (2 : ZMod 61)` y certificación de que `2` es raíz primitiva
   de orden exacto `60` en `(ZMod 61)ˣ` (`2^30 ≠ 1`, `2^20 ≠ 1`, `2^12 ≠ 1`, `2^60 = 1`).
2. `bicondicional_intercambio_cuadrados_mod61`: para todo `n : ZMod 61` con `n ≠ 0`,
   `IsSquare ((2 : ZMod 61) * n) ↔ ¬ IsSquare n` (demostrado puramente por álgebra vía
   `FiniteField.isSquare_iff`).
3. `generalizacion_campo_no_cuadrado` y `familia_primos_5mod8_escalera`: generalización
   universal a cualquier cuerpo `K` y cualquier `c : K` no cuadrado, más la extensión a
   los primos de escape `p ∈ {5, 29, 37, 61, 109}` (`p ≡ 5 mod 8`).
4. `puente_diofantino_N3_exclusion_61`: puente directo a la ecuación diofántica
   `G^2 + 8 * L0^2 = 289 * N_star` de la Sección `8.83` (`c = 2`, `17 ∣ m_G`), deduciendo
   `¬ 61 ∣ G` desde `IsSquare (N_star : ZMod 61)` y `Nat.Coprime G N_star`.
5. `necesidad_hipotesis_y_testigos_1180`: testigos exactos que muestran la necesidad de
   `n ≠ 0` (`n = 0`), de `IsSquare n` (`n = 2`), y de `p ≡ 5 (mod 8)` (contraejemplos en
   `p = 73` con `32^2 = 2` y `p = 97` con `14^2 = 2`).
-/

/-! ### Motor 1: Criterio de Euler y raíz primitiva `2` en `ZMod 61` -/

theorem criterio_euler_y_raiz_primitiva_2_mod61 :
    ((2 : ZMod 61) ^ 30 = -1) ∧
    ((2 : ZMod 61) ^ 60 = 1) ∧
    ((2 : ZMod 61) ^ 20 ≠ 1) ∧
    ((2 : ZMod 61) ^ 12 ≠ 1) ∧
    ¬ IsSquare (2 : ZMod 61) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  have h1 : IsSquare (1 : ZMod 61) := ⟨1, by norm_num⟩
  have h1ne : (1 : ZMod 61) ≠ 0 := by decide
  simpa using no_2_mul_sq_61 1 h1 h1ne

/-! ### Motor 2: Caracterización bicondicional e intercambio en `(ZMod 61)ˣ` -/

theorem bicondicional_intercambio_cuadrados_mod61 (n : ZMod 61) (hn : n ≠ 0) :
    IsSquare ((2 : ZMod 61) * n) ↔ ¬ IsSquare n := by
  have h2_30 : (2 : ZMod 61) ^ 30 = -1 := by decide
  have h2_ne : (2 : ZMod 61) ≠ 0 := by decide
  have hcard : Fintype.card (ZMod 61) / 2 = 30 := by decide
  have hchar : ringChar (ZMod 61) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; norm_num
  have : Fact (Nat.Prime 61) := ⟨by norm_num⟩
  constructor
  · intro h2n hn_sq
    exact no_2_mul_sq_61 n hn_sq hn h2n
  · intro hnsq
    have hiff_n : IsSquare n ↔ n ^ 30 = 1 := by
      simpa [hcard] using (FiniteField.isSquare_iff (F := ZMod 61) hchar hn)
    have hn30_ne1 : n ^ 30 ≠ 1 := fun h1 => hnsq (hiff_n.mpr h1)
    have hn30_sq : (n ^ 30) ^ 2 = 1 := by
      rw [← pow_mul]
      exact ZMod.pow_card_sub_one_eq_one hn
    have hn30 : n ^ 30 = -1 := (sq_eq_one_iff.mp hn30_sq).resolve_left hn30_ne1
    have h2n_ne : (2 : ZMod 61) * n ≠ 0 := mul_ne_zero h2_ne hn
    have hiff_2n : IsSquare ((2 : ZMod 61) * n) ↔ ((2 : ZMod 61) * n) ^ 30 = 1 := by
      simpa [hcard] using (FiniteField.isSquare_iff (F := ZMod 61) hchar h2n_ne)
    apply hiff_2n.mpr
    rw [mul_pow, h2_30, hn30]
    ring

/-! ### Motor 3: Generalización a cuerpos arbitrarios y primos `p ≡ 5 (mod 8)` de la escalera -/

theorem generalizacion_campo_no_cuadrado {K : Type*} [Field K] (c n : K)
    (hc : ¬ IsSquare c) (hn_sq : IsSquare n) (hn : n ≠ 0) :
    ¬ IsSquare (c * n) := by
  rintro ⟨y, hy⟩
  rcases hn_sq with ⟨x, hx⟩
  have hxne : x ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hx; exact hn hx
  apply hc
  refine ⟨y / x, ?_⟩
  field_simp [hxne]
  linear_combination hy - c * hx

private lemma not_isSquare_two_zmod {p : ℕ} (hp : Nat.Prime p)
    (h02 : (0 : ZMod p) ≠ 2) (hne1 : (2 : ZMod p) ^ ((p - 1) / 2) ≠ 1)
    (heven : 2 * ((p - 1) / 2) = p - 1) :
    ¬ IsSquare (2 : ZMod p) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  rintro ⟨x, hx⟩
  have hxne : x ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hx; exact h02 hx.symm
  have hsq : x ^ 2 = (2 : ZMod p) := by linear_combination -hx
  have hpow : (2 : ZMod p) ^ ((p - 1) / 2) = 1 := by
    rw [← hsq, ← pow_mul, heven]
    exact ZMod.pow_card_sub_one_eq_one hxne
  exact hne1 hpow

theorem familia_primos_5mod8_escalera :
    (∀ n : ZMod 5, IsSquare n → n ≠ 0 → ¬ IsSquare ((2 : ZMod 5) * n)) ∧
    (∀ n : ZMod 29, IsSquare n → n ≠ 0 → ¬ IsSquare ((2 : ZMod 29) * n)) ∧
    (∀ n : ZMod 37, IsSquare n → n ≠ 0 → ¬ IsSquare ((2 : ZMod 37) * n)) ∧
    (∀ n : ZMod 61, IsSquare n → n ≠ 0 → ¬ IsSquare ((2 : ZMod 61) * n)) ∧
    (∀ n : ZMod 109, IsSquare n → n ≠ 0 → ¬ IsSquare ((2 : ZMod 109) * n)) := by
  have h5 : ¬ IsSquare (2 : ZMod 5) :=
    not_isSquare_two_zmod (by norm_num) (by decide) (by decide) (by norm_num)
  have h29 : ¬ IsSquare (2 : ZMod 29) :=
    not_isSquare_two_zmod (by norm_num) (by decide) (by decide) (by norm_num)
  have h37 : ¬ IsSquare (2 : ZMod 37) :=
    not_isSquare_two_zmod (by norm_num) (by decide) (by decide) (by norm_num)
  have h109 : ¬ IsSquare (2 : ZMod 109) :=
    not_isSquare_two_zmod (by norm_num) (by decide) (by decide) (by norm_num)
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 37) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 109) := ⟨by norm_num⟩
  refine ⟨?_, ?_, ?_, no_2_mul_sq_61, ?_⟩
  · intro n hn hne; exact generalizacion_campo_no_cuadrado (2 : ZMod 5) n h5 hn hne
  · intro n hn hne; exact generalizacion_campo_no_cuadrado (2 : ZMod 29) n h29 hn hne
  · intro n hn hne; exact generalizacion_campo_no_cuadrado (2 : ZMod 37) n h37 hn hne
  · intro n hn hne; exact generalizacion_campo_no_cuadrado (2 : ZMod 109) n h109 hn hne

/-! ### Motor 4: Puente diofántico directo a `N_3` (Sección `8.83`: `G^2 + 8 L_0^2 = 289 N_*`) -/

theorem puente_diofantino_N3_exclusion_61 (G L0 N_star : ℕ)
    (hN : G ^ 2 + 8 * L0 ^ 2 = 289 * N_star)
    (hcop : Nat.Coprime G N_star)
    (hN_sq : IsSquare (N_star : ZMod 61)) :
    ¬ 61 ∣ G := by
  intro h61G
  have h17ne : (17 : ZMod 61) ≠ 0 := by decide
  have hp61 : Nat.Prime 61 := by norm_num
  have : Fact (Nat.Prime 61) := ⟨hp61⟩
  have h61N : ¬ 61 ∣ N_star := fun h => hp61.not_dvd_one (hcop ▸ Nat.dvd_gcd h61G h)
  have hNne : (N_star : ZMod 61) ≠ 0 := by
    intro h0; exact h61N ((ZMod.natCast_eq_zero_iff N_star 61).mp h0)
  have hZ : ((G ^ 2 + 8 * L0 ^ 2 : ℕ) : ZMod 61) = ((289 * N_star : ℕ) : ZMod 61) := by
    rw [hN]
  push_cast at hZ
  have hG0 : (G : ZMod 61) = 0 := (ZMod.natCast_eq_zero_iff G 61).mpr h61G
  rw [hG0] at hZ
  have h2N_sq : IsSquare ((2 : ZMod 61) * (N_star : ZMod 61)) := by
    refine ⟨4 * (L0 : ZMod 61) / 17, ?_⟩
    field_simp [h17ne]
    have h289 : (289 : ZMod 61) = 17 ^ 2 := by norm_num
    rw [h289] at hZ
    linear_combination -2 * hZ
  exact no_2_mul_sq_61 (N_star : ZMod 61) hN_sq hNne h2N_sq

/-! ### Motor 5: Necesidad de hipótesis y testigos exactos -/

theorem necesidad_hipotesis_y_testigos_1180 :
    (IsSquare (0 : ZMod 61) ∧ IsSquare ((2 : ZMod 61) * 0)) ∧
    (¬ IsSquare (2 : ZMod 61) ∧ (2 : ZMod 61) ≠ 0 ∧ IsSquare ((2 : ZMod 61) * 2)) ∧
    (IsSquare (1 : ZMod 73) ∧ (1 : ZMod 73) ≠ 0 ∧ IsSquare ((2 : ZMod 73) * 1)) ∧
    (IsSquare (1 : ZMod 97) ∧ (1 : ZMod 97) ≠ 0 ∧ IsSquare ((2 : ZMod 97) * 1)) := by
  refine ⟨⟨⟨0, by norm_num⟩, ⟨0, by norm_num⟩⟩,
          ⟨criterio_euler_y_raiz_primitiva_2_mod61.2.2.2.2, by decide, ⟨2, by norm_num⟩⟩,
          ⟨⟨1, by norm_num⟩, by decide, ⟨32, by decide⟩⟩,
          ⟨⟨1, by norm_num⟩, by decide, ⟨14, by decide⟩⟩⟩

/-! ### Teorema Maestro del paquete #1180 -/

theorem teorema_1180_maestro :
    (∀ n : ZMod 61, IsSquare n → n ≠ 0 → ¬ IsSquare ((2 : ZMod 61) * n)) ∧
    (∀ n : ZMod 61, n ≠ 0 → (IsSquare ((2 : ZMod 61) * n) ↔ ¬ IsSquare n)) ∧
    (∀ G L0 N_star : ℕ, G ^ 2 + 8 * L0 ^ 2 = 289 * N_star →
      Nat.Coprime G N_star → IsSquare (N_star : ZMod 61) → ¬ 61 ∣ G) ∧
    (IsSquare (0 : ZMod 61) ∧ IsSquare ((2 : ZMod 61) * 0)) :=
  ⟨no_2_mul_sq_61,
   bicondicional_intercambio_cuadrados_mod61,
   puente_diofantino_N3_exclusion_61,
   necesidad_hipotesis_y_testigos_1180.1⟩

#print axioms no_2_mul_sq_61
#print axioms criterio_euler_y_raiz_primitiva_2_mod61
#print axioms bicondicional_intercambio_cuadrados_mod61
#print axioms generalizacion_campo_no_cuadrado
#print axioms familia_primos_5mod8_escalera
#print axioms puente_diofantino_N3_exclusion_61
#print axioms necesidad_hipotesis_y_testigos_1180
#print axioms teorema_1180_maestro

end MILO.Teorema1180
