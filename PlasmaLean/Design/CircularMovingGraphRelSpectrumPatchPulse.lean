/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumPatchData

/-! # Velocity moments on translated patches -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open Average (Spacetime BoundedBox Channel)

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ}
    {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}

section
variable {Q₁ Q₂ : Flight.Field}

theorem KineticPath.patch_data (w₀ : KineticPath a h m pm p Q₁ Q₂ δ x₀ f)
    (i : Fin 6) {C : ℝ} (cf : M+T*N ≤ C) (ca : ρ*(M+T*N)+N ≤ C)
    {χ : Spacetime → ℂ} (c : ContDiff ℝ ∞ χ) (kc : HasCompactSupport χ)
    {S : ℝ} (le : S ≤ T) (sub : tsupport χ ⊆ slab S)
    {W : ℝ} (b : ∀ x, ‖χ x‖ ≤ W)
    {K : Set Spacetime} (ck : IsCompact K) (one : ∀ x ∈ K, χ x = 1)
    (y : Space) {J : ℝ} (bd : (∫ x in tsupport (shift y χ),
      (intensity Q₁ Q₂ x)^2) ≤ J)
    {L : ℝ} {F : XP → ℝ} (mf : Measurable F) (fi : Integrable F volume)
    (ri : Represents T i f F) (cap : ∀ x v, v ∉ closedBall 0 L → F (x,v) = 0) :
    PatchData K χ S L C ((W*C*‖q i‖)^2*J*(Average.ν (L+1)).real univ) (m i) (rate i) δ
      (fun x v => F (move y x,v)) := by
  obtain ⟨A,ma,ai,ra⟩ := path_representative w₀.spatial_cont T i
  let Y := phaseForce (m i) (q i) Q₁ Q₂
  let a' : Channel → XP → ℂ := fun j z => coefficient F A Y j z
  have sl : slab S ⊆ slab T := fun _ e => ⟨e.1,e.2.trans_le le⟩
  have ss := shift_sub y (sub.trans sl)
  have bounds := fun P => w₀.density_bounds i ri ra mf ma ss P cf ca
  refine ⟨mf.comp (mp y L).measurable,?_,moved_box y (bounds L).1,
    moved_box y (bounds (L+1)).1,fun _ _ _ => cap _ _,fun j => a' j ∘ translate y,?_,?_,?_⟩
  · have hpos := ri.positive mf (C:=C) (fun t ht =>
      (w₀.box t ht).mono ((add_le_add_right
        (mul_le_mul_of_nonneg_right ht.2 a.safe.growth) _).trans cf))
      (shift_compact y kc).measurableSet ss L
    rw [Measure.restrict_prod_eq_prod_univ,
      ae_restrict_iff' ((shift_compact y kc).measurableSet.prod MeasurableSet.univ)] at hpos
    rw [Measure.restrict_prod_eq_prod_univ,
      ae_restrict_iff' (ck.measurableSet.prod MeasurableSet.univ)]
    filter_upwards [(mp y L).quasiMeasurePreserving.ae hpos] with z hz
    intro hz'
    apply hz
    refine ⟨subset_tsupport _ ?_,mem_univ _⟩
    change shift y χ (translate y z).1 ≠ 0
    rw [shift_eval,one z.1 hz'.1]
    exact one_ne_zero
  · intro j
    have e := moved_box y ((bounds (L+1)).2 Y j)
    rcases j with _|(_|l) <;> exact e
  · intro l
    exact moved_square y (force_square (A:=A) (pm i) (q i) _ _ (shift_smooth y c).continuous
      (shift_compact y kc) (fun x => b (x-offset y)) (bounds (L+1)).1 bd l)
  · intro φ s t d kt st
    exact moved_law y (w₀.interior_law i ri ra fi ai s) t d kt (st.trans sl)

end

theorem patch_data (r : Pulse a h m pm k p D δ R x₀ u₀ u f)
    (i : Fin 6) {C : ℝ} (cf : M+T*N ≤ C) (ca : ρ*(M+T*N)+N ≤ C)
    {χ : Spacetime → ℂ} (c : ContDiff ℝ ∞ χ) (kc : HasCompactSupport χ)
    {S : ℝ} (le : S ≤ T) (sub : tsupport χ ⊆ slab S)
    {W : ℝ} (b : ∀ x, ‖χ x‖ ≤ W)
    {K : Set Spacetime} (ck : IsCompact K) (one : ∀ x ∈ K, χ x = 1)
    (y : Space) {J : ℝ} (bd : (∫ x in tsupport (shift y χ),
      (intensity (E k p u) (B k p D u) x)^2) ≤ J)
    {L : ℝ} {F : XP → ℝ} (mf : Measurable F) (fi : Integrable F volume)
    (ri : Represents T i f F) (cap : ∀ x v, v ∉ closedBall 0 L → F (x,v) = 0) :
    PatchData K χ S L C ((W*C*‖q i‖)^2*J*(Average.ν (L+1)).real univ) (m i) (rate i) δ
      (fun x v => F (move y x,v)) :=
  r.kineticPath.patch_data i cf ca c kc le sub b ck one y bd mf fi ri cap

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
