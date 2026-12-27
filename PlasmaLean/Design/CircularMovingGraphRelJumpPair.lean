/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpeciesSupportMild
public import PlasmaLean.Design.CircularMovingGraphRelMildUnique

/-! # Compatible kinetic solutions in both phase norms -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.RelJump
open Fields MeasureTheory Set Filter Topology WaveZone Bath Burn.Rel.Mild
open Burn.Rel.Flight Burn.Rel.Flight.Species
open scoped ENNReal RealInnerProductSpace NNReal

abbrev Square := Lp ℝ 2 ν

def intersection : Submodule ℝ (Total × Square) where
  carrier := {z | ⇑z.1 =ᵐ[ν] ⇑z.2}
  zero_mem' := by
    change ⇑(0 : Total) =ᵐ[ν] ⇑(0 : Square)
    simp
  add_mem' := by
    intro x y hx hy
    change ⇑(x.1+y.1) =ᵐ[ν] ⇑(x.2+y.2)
    exact (Lp.coeFn_add _ _).trans ((Filter.EventuallyEq.add hx hy).trans
      (Lp.coeFn_add _ _).symm)
  smul_mem' := by
    intro c x hx
    change ⇑(c • x.1) =ᵐ[ν] ⇑(c • x.2)
    filter_upwards [Lp.coeFn_smul c x.1,Lp.coeFn_smul c x.2,
      (show ⇑x.1 =ᵐ[ν] ⇑x.2 from hx)] with z a b h
    rw [a,b,Pi.smul_apply,Pi.smul_apply,h]

theorem intersection_closed : IsClosed (intersection : Set (Total × Square)) := by
  apply IsSeqClosed.isClosed
  intro x z hx h
  exact tendstoInMeasure_ae_unique
    ((tendstoInMeasure_of_tendsto_Lp ((continuous_fst.tendsto z).comp h)).congr_left
      (show ∀ n, ⇑(x n).1 =ᵐ[ν] ⇑(x n).2 from hx))
    (tendstoInMeasure_of_tendsto_Lp ((continuous_snd.tendsto z).comp h))

instance : CompleteSpace intersection :=
  @IsClosed.completeSpace_coe _ _ _ _ intersection_closed

theorem project_path {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y]
    {F : ℝ → X → X} {G : ℝ → Y → Y} {x₀ : X} {y : ℝ → X} {T : ℝ} {K : ℝ≥0}
    (P : X →L[ℝ] Y) (h : ∀ t x, P (F t x) = G t (P x))
    (b : Gain F K T) (e : Burn.Rel.Mild.Path F x₀ T y) :
    Burn.Rel.Mild.Path G (P x₀) T (fun t => P (y t)) := by
  refine ⟨P.continuous.comp e.cont,?_⟩
  intro t ht
  rw [e.equation t ht,ODE.picard_apply,ODE.picard_apply,map_add,
    ← P.intervalIntegral_comp_comm ((b.along e.cont).intervalIntegrable ..)]
  congr 1
  exact intervalIntegral.integral_congr (fun _ _ => h _ _)

variable {F : ℝ → Total → Total} {G : ℝ → Square → Square} {K L : ℝ≥0} {T : ℝ}

def Compatible (F : ℝ → Total → Total) (G : ℝ → Square → Square) : Prop :=
  ∀ t (x : Total) (y : Square), ⇑x =ᵐ[ν] ⇑y → ⇑(F t x) =ᵐ[ν] ⇑(G t y)

def both (h : Compatible F G) (t : ℝ) (z : intersection) : intersection :=
  ⟨(F t z.val.1,G t z.val.2),h t _ _ z.property⟩

theorem both_gain (h : Compatible F G) (a : Gain F K T) (b : Gain G L T) :
    Gain (both h) (max K L) T := by
  constructor
  · exact ((a.joint.comp (continuous_fst.prodMk (continuous_snd.subtypeVal.fst))).prodMk
      (b.joint.comp (continuous_fst.prodMk (continuous_snd.subtypeVal.snd)))).subtype_mk _
  intro t ht
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (F t x.val.1,G t x.val.2) (F t y.val.1,G t y.val.2) ≤
    _ * dist x.val y.val
  rw [Prod.dist_eq,Prod.dist_eq,NNReal.coe_max]
  exact max_le (((a.lip t ht).dist_le_mul _ _).trans
    (mul_le_mul (le_max_left _ _) (le_max_left _ _) dist_nonneg (by positivity)))
    (((b.lip t ht).dist_le_mul _ _).trans
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) dist_nonneg (by positivity)))

theorem paired_path (h : Compatible F G) (a : Gain F K T) (b : Gain G L T)
    (p : 0 ≤ T) {x : Total} {y : Square} (e : ⇑x =ᵐ[ν] ⇑y) :
    ∃ f g, Burn.Rel.Mild.Path F x T f ∧ Burn.Rel.Mild.Path G y T g ∧
      ∀ t, ⇑(f t) =ᵐ[ν] ⇑(g t) := by
  have d := both_gain h a b
  obtain ⟨z,l⟩ := path_exists d p ⟨(x,y),e⟩
  let A := (ContinuousLinearMap.fst ℝ Total Square).comp intersection.subtypeL
  let B := (ContinuousLinearMap.snd ℝ Total Square).comp intersection.subtypeL
  exact ⟨fun t => A (z t),fun t => B (z t),
    project_path (G := F) A (fun _ _ => rfl) d l,
    project_path (G := G) B (fun _ _ => rfl) d l,fun t => (z t).property⟩

end PlasmaLean.Circular.Construction.Flow.Persist.RelJump
