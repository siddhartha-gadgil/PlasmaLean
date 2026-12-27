/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallStrainHeight

/-! # Reversible evolution on the energy completion -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

variable {E V₀ : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [CompleteSpace V₀]

/-- Time is two-sided. The velocity is measured in the physical mass Hilbert space. -/
structure Global (J : V₀ →L[ℝ] E) (x : V₀) (y : E) (u : ℝ → V₀) (v : ℝ → E) : Prop where
  u_zero : u 0 = x
  v_zero : v 0 = y
  cu : Continuous u
  cv : Continuous v
  du : ∀ t, HasDerivAt (fun s => J (u s)) (v t) t
  dv : ∀ t, HasDerivAt (fun s => J.adjoint (v s)) (-u t + J.adjoint (J (u t))) t


private theorem reflect {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {t : ℝ} {v : F} (d : HasDerivWithinAt f v (Ici 0) (-t)) :
    HasDerivWithinAt (fun s => f (-s)) (-v) (Iic 0) t := by
  have h := d.scomp t (h := fun s => -s) (hasDerivAt_id' t).neg.hasDerivWithinAt
    (show MapsTo (fun s : ℝ => -s) (Iic 0) (Ici 0) from fun s hs => neg_nonneg.mpr hs)
  simpa [Function.comp_def] using h

private theorem join_d {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ → F} (l : ∀ t ≤ 0, HasDerivWithinAt f (g t) (Iic 0) t)
    (r : ∀ t ≥ 0, HasDerivWithinAt f (g t) (Ici 0) t) :
    ∀ t, HasDerivAt f (g t) t := by
  intro t
  rcases lt_trichotomy t 0 with h|rfl|h
  · exact (l t h.le).hasDerivAt (Iic_mem_nhds h)
  · simpa only [Iic_union_Ici,hasDerivWithinAt_univ] using (l _ le_rfl).union (r _ le_rfl)
  · exact (r t h.le).hasDerivAt (Ici_mem_nhds h)

variable {J : V₀ →L[ℝ] E} {x : V₀} {y : E} {f : ℝ → V₀} {g : ℝ → E}

theorem Global.future (h : Global J x y f g) : EnergyWave.Solution J 1 x y f g :=
  ⟨h.u_zero,h.v_zero,h.cu.continuousOn,h.cv.continuousOn,
    fun t _ => (h.du t).hasDerivWithinAt,
    fun t _ => by simpa using (h.dv t).hasDerivWithinAt (s := Ici 0)⟩

theorem Global.reverse (h : Global J x y f g) :
    Global J x (-y) (fun t => f (-t)) (fun t => -g (-t)) := by
  refine ⟨by simp [h.u_zero],by simp [h.v_zero],h.cu.comp continuous_neg,
    (h.cv.comp continuous_neg).neg,?_,?_⟩
  · intro t
    simpa [Function.comp_def] using
      (h.du (-t)).scomp t (h := fun s => -s) (hasDerivAt_id' t).neg
  intro t
  simpa [Function.comp_def,add_comm] using!
    ((h.dv (-t)).scomp t (h := fun s => -s) (hasDerivAt_id' t).neg).neg

theorem Global.energy (h : Global J x y f g) (t : ℝ) :
    ‖g t‖^2 + (‖f t‖^2 - ‖J (f t)‖^2) = ‖y‖^2 + (‖x‖^2 - ‖J x‖^2) := by
  have e {u : ℝ → V₀} {w : ℝ → E} {z : E}
      (r : EnergyWave.Solution J 1 x z u w) (a : ℝ) (ha : 0 ≤ a) :
      ‖w a‖^2 + (‖u a‖^2 - ‖J (u a)‖^2) = ‖z‖^2 + (‖x‖^2 - ‖J x‖^2) := by
    simpa only [one_mul,r.u_zero,r.v_zero,add_sub_assoc] using
      EnergyWave.conservation J 1 r.cu r.cv r.du r.dv a ha
  rcases le_total 0 t with l|l
  · exact e h.future t l
  simpa using e h.reverse.future (-t) (neg_nonneg.mpr l)


private theorem combine {p : ℝ → V₀} {q : ℝ → E}
    (h : EnergyWave.Solution J 1 x y f g) (k : EnergyWave.Solution J 1 x (-y) p q) :
    ∃ F G, Global J x y F G := by
  let F := fun t => if 0 ≤ t then f t else p (-t)
  let G := fun t => if 0 ≤ t then g t else -q (-t)
  have fr : EqOn F f (Ici 0) := fun _ ht => ite_eq_left ht
  have gr : EqOn G g (Ici 0) := fun _ ht => ite_eq_left ht
  have fl : EqOn F (fun t => p (-t)) (Iic 0) := by
    intro t ht
    rcases (show t ≤ 0 from ht).eq_or_lt with rfl|l
    · simp [F,h.u_zero,k.u_zero]
    exact ite_eq_right l.not_ge
  have gl : EqOn G (fun t => -q (-t)) (Iic 0) := by
    intro t ht
    rcases (show t ≤ 0 from ht).eq_or_lt with rfl|l
    · simp [G,h.v_zero,k.v_zero]
    exact ite_eq_right l.not_ge
  have mt : MapsTo (fun s : ℝ => -s) (Iic 0) (Ici 0) :=
    fun _ hs => neg_nonneg.mpr hs
  refine ⟨F,G,(fr le_rfl).trans h.u_zero,(gr le_rfl).trans h.v_zero,?_,?_,?_,?_⟩
  · rw [← continuousOn_univ,← Iic_union_Ici (a := (0:ℝ))]
    exact ((k.cu.comp continuous_neg.continuousOn mt).congr fl).union_of_isClosed
      (h.cu.congr fr) isClosed_Iic isClosed_Ici
  · rw [← continuousOn_univ,← Iic_union_Ici (a := (0:ℝ))]
    exact ((k.cv.comp continuous_neg.continuousOn mt).neg.congr gl).union_of_isClosed
      (h.cv.congr gr) isClosed_Iic isClosed_Ici
  · apply join_d (g := G)
    · intro t ht
      rw [gl ht]
      exact (reflect (k.du _ (mt ht))).congr
        (fun z hz => congrArg J (fl hz)) (congrArg J (fl ht))
    intro t ht
    rw [gr ht]
    exact (h.du _ ht).congr (fun z hz => congrArg J (fr hz)) (congrArg J (fr ht))
  apply join_d (g := fun t => -F t + J.adjoint (J (F t)))
  · intro t ht
    have d := (reflect (t := t) (k.dv (-t) (mt ht))).neg
    rw [neg_neg,one_smul] at d
    rw [fl ht]
    apply d.congr
    · intro z hz
      rw [gl hz]
      exact map_neg _ _
    rw [gl ht]
    exact map_neg _ _
  intro t ht
  have d := h.dv t ht
  rw [one_smul] at d
  rw [fr ht]
  exact d.congr (fun z hz => congrArg J.adjoint (gr hz)) (congrArg J.adjoint (gr ht))

theorem global_wave (inj : Function.Injective J) (den : DenseRange J) (x : V₀) (y : E) :
    ∃ f g, Global J x y f g ∧ ∀ a b, Global J x y a b → f = a ∧ g = b := by
  obtain ⟨u,v,h,_,pos⟩ := EnergyWave.evolution J 1 inj den x y
  obtain ⟨a,b,k,_,neg⟩ := EnergyWave.evolution J 1 inj den x (-y)
  obtain ⟨F,G,d⟩ := combine h k
  refine ⟨F,G,d,?_⟩
  intro l m t
  have p := pos _ _ t.future
  have n := neg _ _ t.reverse.future
  have e := pos _ _ d.future
  have j := neg _ _ d.reverse.future
  have eq (z : ℝ) : F z = l z ∧ G z = m z := by
    rcases le_total 0 z with r|r
    · exact ⟨(e.1 r).symm.trans (p.1 r),(e.2 r).symm.trans (p.2 r)⟩
    have w : -z ∈ Ici (0:ℝ) := neg_nonneg.mpr r
    exact ⟨by simpa using (j.1 w).symm.trans (n.1 w),
      by simpa using (j.2 w).symm.trans (n.2 w)⟩
  exact ⟨funext fun z => (eq z).1,funext fun z => (eq z).2⟩

end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
