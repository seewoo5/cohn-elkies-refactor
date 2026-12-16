module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.Order.T5

/-!
# Sums of `ℕ∞`-valued functions

Sums of constants, and `(⋃ i, s i).encard = ∑' i, (s i).encard` for pairwise disjoint families of
sets. Summability, reindexing and sums over disjoint unions are the general lemmas of
`Mathlib.Topology.Algebra.InfiniteSum.Order` (`CompleteLattice.summable`, `tsum_eq_iSup_sum`,
`tsum_comp_eq_tsum_of_bijective`, `tsum_iUnion_eq_tsum`).
-/

@[expose] public section

namespace ENat

variable {α : Type*}

theorem tsum_const (c : ℕ∞) : ∑' _ : α, c = ENat.card α * c := by
  rcases finite_or_infinite α with h | h
  · have := Fintype.ofFinite α
    simp [tsum_fintype, ENat.card_eq_coe_fintype_card, nsmul_eq_mul]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [ENat.card_eq_top_of_infinite, ENat.top_mul hc, tsum_eq_iSup_sum]
  refine iSup_eq_top.2 fun b hb ↦ ?_
  obtain ⟨s, hs⟩ := Finset.exists_card_eq (α := α) (b.toNat + 1)
  have h₁ : b < (s.card : ℕ∞) := by
    rw [← ENat.natCast_toNat hb.ne, hs]
    exact_mod_cast Nat.lt_succ_self _
  have h₂ : (s.card : ℕ∞) ≤ ∑ _a ∈ s, c := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      le_mul_of_one_le_right' (a := (s.card : ℕ∞)) (Order.one_le_iff_ne_zero.2 hc)
  exact ⟨s, h₁.trans_le h₂⟩

theorem tsum_subtype_const (s : Set α) (c : ℕ∞) :
    ∑' _ : s, c = s.encard * c := by
  rw [ENat.tsum_const, Set.encard]

theorem tsum_one : ∑' _ : α, 1 = ENat.card α := by
  simp [ENat.tsum_const]

theorem tsum_subtype_one (s : Set α) : ∑' _ : s, 1 = s.encard := by
  rw [ENat.tsum_one, Set.encard]

end ENat

/-- `(⋃ i, s i).encard = ∑' i, (s i).encard` for pairwise disjoint sets `s i`. -/
theorem Set.encard_disjoint_union_eq_tsum {ι α : Type*} {s : ι → Set α}
    (hs : Set.PairwiseDisjoint Set.univ s) : (⋃ i, s i).encard = ∑' i, (s i).encard := by
  simpa [ENat.tsum_subtype_one] using
    tsum_iUnion_eq_tsum (f := fun _ : α ↦ (1 : ℕ∞)) (t := s)
      (by simpa [Set.PairwiseDisjoint, Set.pairwise_univ] using hs)
