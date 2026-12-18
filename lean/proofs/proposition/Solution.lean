import Target
import Mathlib

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro proposed
  let K := ZMod 7
  let L := GaloisField 7 5
  have baseCard : Nat.card K = 7 := by
    change Nat.card (ZMod 7) = 7
    rw [Nat.card_eq_fintype_card, ZMod.card]
  have degree : Module.finrank K L = 5 := GaloisField.finrank 7 (by decide)
  obtain ⟨x, order, _, norm, _⟩ :=
    proposed K L 7 baseCard degree (by decide) 0 2 (by decide)
  have xp : x ^ 5602 = 1 := by
    have eq : orderOf x = 5602 := order
    rw [← eq, pow_orderOf_eq_one]
  have mapped := FiniteField.algebraMap_norm_eq_pow_sum K L x
  rw [norm, baseCard, degree] at mapped
  norm_num [Finset.sum_range_succ] at mapped
  have normSq : algebraMap K L (2 ^ 2) = algebraMap K L 1 := by
    rw [map_pow, mapped, ← pow_mul, map_one]
    exact xp
  have inBase : (2 : ZMod 7) ^ 2 = 1 := (FaithfulSMul.algebraMap_injective K L) normSq
  exact (by decide : (2 : ZMod 7) ^ 2 ≠ 1) inBase
