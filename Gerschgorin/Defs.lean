import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # 复方阵的行圆盘 -/

namespace Gerschgorin

variable {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)

/-- 第 i 行的半径。求和时删去对角元。 -/
noncomputable def radius (i : n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ‖A i j‖

/-- 以对角元为圆心的闭圆盘，包含边界。 -/
def disc (i : n) : Set ℂ :=
  {z | ‖z - A i i‖ ≤ radius A i}

/-- 所有行圆盘的并集。 -/
def region : Set ℂ :=
  ⋃ i, disc A i

theorem radius_nonneg (i : n) : 0 ≤ radius A i :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem mem_region_iff (z : ℂ) :
    z ∈ region A ↔ ∃ i, ‖z - A i i‖ ≤ radius A i := by
  unfold region
  rw [Set.mem_iUnion]
  rfl

end Gerschgorin
