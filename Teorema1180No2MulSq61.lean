import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace CuadradosMagicos3x3.Nivel3.Seccion8_83

/-- Extracto fiel del Teorema #1180 del Índice Maestro de MILO
    (`FORMAL_N3/EscaleraSuperiorYMod289_61_8_83.lean`, líneas 39–54, Sección `8.83`):
    en `ZMod 61`, si `n ≠ 0` es cuadrado, entonces `2 * n` no es cuadrado. -/
theorem no_2_mul_sq_61 (n : ZMod 61) (h : IsSquare n) (hn : n ≠ 0) :
    ¬ IsSquare ((2 : ZMod 61) * n) := by
  have hne1 : ((2 : ZMod 61)) ^ 30 ≠ 1 := by decide
  have h02 : (0 : ZMod 61) ≠ 2 := by decide
  have : Fact (Nat.Prime 61) := ⟨by norm_num⟩
  rintro ⟨y, hy⟩
  rcases h with ⟨x, hx⟩
  have hxne : x ≠ 0 := by intro h0; rw [h0, mul_zero] at hx; exact hn hx
  have h2sq : (y / x) ^ 2 = (2 : ZMod 61) := by
    field_simp [hxne]; linear_combination -hy + 2 * hx
  have h30 : ((2 : ZMod 61)) ^ 30 = 1 := by
    rw [← h2sq, ← pow_mul]
    have hyne : y / x ≠ 0 := by
      intro h0; exact h02 (by simpa [h0] using h2sq)
    exact ZMod.pow_card_sub_one_eq_one hyne
  exact hne1 h30

#print axioms no_2_mul_sq_61

end CuadradosMagicos3x3.Nivel3.Seccion8_83
