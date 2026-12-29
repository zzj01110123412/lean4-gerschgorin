import Gerschgorin.Proof
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Data.Multiset.Fintype

noncomputable section
open Polynomial Matrix Set
open scoped Classical
namespace Gerschgorin
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- 特征多项式在区域 U 中的根数，保留代数重数。 -/
def eigenCount (A : Matrix n n ℂ) (U : Set ℂ) : ℕ :=
  (A.charpoly.roots.filter (· ∈ U)).card

lemma eval_char (A : Matrix n n ℂ) (z : ℂ) :
    A.charpoly.eval z = (z • (1 : Matrix n n ℂ) - A).det := by
  rw [charpoly, eval_det, matPolyEquiv_charmatrix, eval_sub, eval_X, eval_C,
    scalar_apply, smul_one_eq_diagonal]

lemma root_eigen {A : Matrix n n ℂ} {z : ℂ} (hz : z ∈ A.charpoly.roots) :
    Module.End.HasEigenvalue A.toLin' z := by
  have hd := (mem_roots A.charpoly_monic.ne_zero).mp hz
  rw [IsRoot.def, eval_char] at hd
  have hd' : (A - z • (1 : Matrix n n ℂ)).det = 0 := by
    rw [← neg_sub, det_neg, hd, mul_zero]
  have h := LinearMap.bot_lt_ker_of_det_eq_zero
    (f := (A - z • (1 : Matrix n n ℂ)).toLin') (by rwa [LinearMap.det_toLin'])
  rw [map_sub, map_smul, toLin'_one] at h
  rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def]
  exact ne_of_gt h

/-- 逐个列出根，允许相同的值出现在不同位置。 -/
lemma list_roots (A : Matrix n n ℂ) :
    ∃ f : n → ℂ, A.charpoly.roots = Finset.univ.val.map f := by
  let m := A.charpoly.roots
  have hc : Fintype.card n = Fintype.card m := by
    rw [Multiset.card_coe, ← A.charpoly_natDegree_eq_dim]
    simpa [m] using natDegree_eq_card_roots (IsAlgClosed.splits A.charpoly)
  let e := Fintype.equivOfCardEq hc
  refine ⟨(fun x : m => (x : ℂ)) ∘ e, ?_⟩
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv, Multiset.map_univ_coe]

lemma roots_iff_eval (A : Matrix n n ℂ) (f : n → ℂ) :
    A.charpoly.roots = Finset.univ.val.map f ↔
      ∀ z : ℂ, A.charpoly.eval z = ∏ i, (z - f i) := by
  have he (z : ℂ) : (∏ i, (X - C (f i))).eval z = ∏ i, (z - f i) := by
    simp [eval_prod]
  constructor
  · intro h z
    have H := eq_prod_roots_of_monic_of_splits_id A.charpoly_monic (IsAlgClosed.splits _)
    rw [h, Multiset.map_map] at H
    rw [H]
    exact he z
  · intro h
    have H : A.charpoly = ∏ i, (X - C (f i)) :=
      Polynomial.funext fun z => (h z).trans (he z).symm
    rw [H]
    have hr := roots_multiset_prod_X_sub_C (Finset.univ.val.map f)
    rw [Multiset.map_map] at hr
    exact hr

lemma count_list {A : Matrix n n ℂ} {f : n → ℂ}
    (hf : A.charpoly.roots = Finset.univ.val.map f) (U : Set ℂ) :
    eigenCount A U = (Finset.univ.filter fun i => f i ∈ U).card := by
  rw [eigenCount, hf, Multiset.filter_map, Multiset.card_map]
  rfl

end Gerschgorin
