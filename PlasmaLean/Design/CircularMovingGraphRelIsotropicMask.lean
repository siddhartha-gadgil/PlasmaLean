/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorRun

/-! # Invariant regions for homogeneous six-component data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open scoped NNReal RealInnerProductSpace ContDiff

open scoped Interval


open scoped ENNReal
namespace Isotropic
open Pulse.Exterior RelBackground Column

variable {S : Set Species.Momentum} (h : MeasurableSet S)

def taken (x : Cell) : Cell :=
  ((Lp.memLp x).indicator (h).nullMeasurableSet).toLp _

theorem taken_ae (x : Cell) :
    ⇑(taken h x) =ᵐ[Species.μ] S.indicator (⇑x) := MemLp.coeFn_toLp _

theorem taken_size (x : Cell) : ‖taken h x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [taken_ae h x] with y e
  rw [e]
  by_cases h : y ∈ S <;> simp [h]

def restrictor : Cell →L[ℝ] Cell :=
  LinearMap.mkContinuous
    { toFun := taken h
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [taken_ae h (u+v),taken_ae h u,taken_ae h v,Lp.coeFn_add u v,
          Lp.coeFn_add (taken h u) (taken h v)] with x e i j a b
        rw [b,Pi.add_apply,i,j,e]
        by_cases h : x ∈ S <;> simp only [indicator,h,ite_true,ite_false,a,Pi.add_apply,add_zero]
      map_smul' := by
        intro c u
        apply Lp.ext
        filter_upwards [taken_ae h (c • u),taken_ae h u,Lp.coeFn_smul c u,
          Lp.coeFn_smul c (taken h u)] with x e i a b
        rw [RingHom.id_apply,b,Pi.smul_apply,i,e]
        by_cases h : x ∈ S <;> simp [h,a] }
    1 (taken_size h)

theorem restrictor_ae (x : Cell) :
    ⇑(restrictor h x) =ᵐ[Species.μ] S.indicator (⇑x) := taken_ae h x


/-- Static transport in the homogeneous equation. -/
def still (_ _ : ℝ) : Cell →ₗᵢ[ℝ] Cell := LinearIsometry.id

theorem stays : Streaming still :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, continuous_snd.snd⟩

theorem holds : Mild.Preserves still := fun _ _ _ _ a => a

variable {u : Cell} {f : ℝ → Cell} {F : ℝ → Cell → Cell} {K : ℝ≥0}
    {M N ρ T : ℝ}

include h in
theorem protected_box (z : Solves still ρ F u T f) (g : Gain F K T)
    (pm : 0 ≤ M) (pr : 0 ≤ ρ)
    (b : ∀ᵐ y ∂Species.μ, y ∈ S → u y ∈ Icc 0 M)
    (d : ∀ t ∈ Icc 0 T, ∀ᵐ y ∂Species.μ, y ∈ S → F t (f t) y ∈ Icc 0 (ρ*M))
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ∀ᵐ y ∂Species.μ, y ∈ S → f t y ∈ Icc 0 M := by
  let A := restrictor h
  have c (s t : ℝ) (x : Cell) : A (carry still ρ s t x) = carry still ρ s t (A x) :=
    map_smul A _ x
  have v : Solves still ρ (fun t _ => A (F t (f t))) (A u) T (fun t => A (f t)) := by
    refine ⟨A.continuous.comp z.cont, ?_⟩
    intro x hx
    have i : Continuous (fun s => carry still ρ s x (F s (f s))) :=
      (stays.carry_cont ρ).comp (continuous_id.prodMk (continuous_const.prodMk (g.along z.cont)))
    rw [z.equation x hx, map_add, c, ← A.intervalIntegral_comp_comm (i.intervalIntegrable ..)]
    congr 1
    exact intervalIntegral.integral_congr fun s _ => c s x _
  have k : Gain (fun t (_ : Cell) => A (F t (f t))) 0 T :=
    ⟨A.continuous.comp ((g.along z.cont).comp continuous_fst),
      fun _ _ => LipschitzWith.const _⟩
  have mask {l : ℝ} (pl : 0 ≤ l) {w : Cell}
      (i : ∀ᵐ y ∂Species.μ, y ∈ S → w y ∈ Icc 0 l) : Box l (A w) := by
    filter_upwards [i,restrictor_ae h w] with y e r
    unfold A
    rw [r]
    by_cases m : y ∈ S
    · rw [indicator_of_mem m]; exact e m
    rw [indicator_of_notMem m]
    exact ⟨le_rfl,pl⟩
  have a := v.box stays holds k (mask pm b) (N := 0)
    (fun s hs => by simpa only [mul_zero,add_zero] using mask (mul_nonneg pr pm) (d s hs)) ht
  simp only [mul_zero,add_zero] at a
  filter_upwards [a,restrictor_ae h (f t)] with y e r m
  rwa [show A = restrictor h from rfl, r,indicator_of_mem m] at e

end Isotropic
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
