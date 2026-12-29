import Gerschgorin.Roots

noncomputable section
open Polynomial Matrix Set
open scoped Classical
namespace Gerschgorin
variable {n : Type*} [Fintype n] [DecidableEq n]

variable {B : unitInterval → Matrix n n ℂ} {U V : Set ℂ}

/-- 固定哪些位置属于第一组，所有相容的参数构成闭集。 -/
lemma closed_pattern (hB : Continuous B) (hU : IsCompact U) (hV : IsCompact V)
    (s : Finset n) :
    IsClosed {t | ∃ f : n → ℂ, (B t).charpoly.roots = Finset.univ.val.map f ∧
      ∀ i, f i ∈ (if i ∈ s then U else V)} := by
  let K : Set (n → ℂ) := {f | ∀ i, f i ∈ (if i ∈ s then U else V)}
  have hK : IsCompact K := by
    apply isCompact_pi_infinite (s := fun i => if i ∈ s then U else V)
    intro i
    split <;> assumption
  let R : Set (unitInterval × (n → ℂ)) :=
    {p | (B p.1).charpoly.roots = Finset.univ.val.map p.2}
  have hR : IsClosed R := by
    simp only [R, roots_iff_eval, eval_char]
    rw [Set.setOf_forall]
    apply isClosed_iInter
    intro z
    apply isClosed_eq
    · exact (continuous_const.sub (hB.comp continuous_fst)).matrix_det
    · exact continuous_finset_prod _ fun i _ =>
        continuous_const.sub ((continuous_apply i).comp continuous_snd)
  have hc := ((isCompact_univ.prod hK).inter_right hR).image continuous_fst
  convert hc.isClosed using 1
  ext t
  constructor
  · rintro ⟨f, hf, hs⟩
    exact ⟨(t,f), ⟨⟨Set.mem_univ _, hs⟩, hf⟩, rfl⟩
  · rintro ⟨⟨t,f⟩, ⟨⟨_, hs⟩, hf⟩, rfl⟩
    exact ⟨f, hf, hs⟩

/-- 任意计数条件都对应于有限多个闭集的并。 -/
lemma closed_count (hB : Continuous B) (hU : IsCompact U) (hV : IsCompact V)
    (hd : Disjoint U V) (hall : ∀ t, ∀ z ∈ (B t).charpoly.roots, z ∈ U ∪ V)
    (P : ℕ → Prop) : IsClosed {t | P (eigenCount (B t) U)} := by
  let S := {s : Finset n // P s.card}
  have eq : {t | P (eigenCount (B t) U)} =
      ⋃ s : S, {t | ∃ f : n → ℂ, (B t).charpoly.roots = Finset.univ.val.map f ∧
        ∀ i, f i ∈ (if i ∈ s.val then U else V)} := by
    ext t
    rw [Set.mem_iUnion]
    constructor
    · intro hp
      obtain ⟨f, hf⟩ := list_roots (B t)
      change P (eigenCount (B t) U) at hp
      rw [count_list hf] at hp
      refine ⟨⟨_, hp⟩, f, hf, ?_⟩
      intro i
      have hi := hall t (f i) (by rw [hf]; exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split
      · assumption
      · exact hi.resolve_left (by assumption)
    · rintro ⟨s, f, hf, hs⟩
      have he : (Finset.univ.filter fun i => f i ∈ U) = s.val := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        specialize hs i
        by_cases hi : i ∈ s.val
        · rw [if_pos hi] at hs
          exact iff_of_true hs hi
        · rw [if_neg hi] at hs
          exact iff_of_false (fun hu => Set.disjoint_left.mp hd hu hs) hi
      change P (eigenCount (B t) U)
      rw [count_list hf, he]
      exact s.property
  rw [eq]
  exact isClosed_iUnion_of_finite fun s => closed_pattern hB hU hV s.val

theorem count_constant (hB : Continuous B) (hU : IsCompact U) (hV : IsCompact V)
    (hd : Disjoint U V) (hall : ∀ t, ∀ z ∈ (B t).charpoly.roots, z ∈ U ∪ V) :
    eigenCount (B 1) U = eigenCount (B 0) U := by
  let T := {t | eigenCount (B t) U = eigenCount (B 0) U}
  have ht : IsClopen T := by
    constructor
    · exact closed_count hB hU hV hd hall (· = eigenCount (B 0) U)
    · exact isClosed_compl_iff.mp (closed_count hB hU hV hd hall (· ≠ eigenCount (B 0) U))
  have hu : T = Set.univ := ht.eq_univ ⟨0, rfl⟩
  show (1 : unitInterval) ∈ T
  rw [hu]
  exact Set.mem_univ _

end Gerschgorin
