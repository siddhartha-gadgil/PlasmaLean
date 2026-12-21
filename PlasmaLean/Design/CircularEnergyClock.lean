/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPhaseJacobian

/-! # The energy component of the phase one-form and the clock -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.PhaseData
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} {g : Flow p π} {θ : ℝ} (D : PhaseData g θ)

local notation "Chart" => ℝ × ℝ × Plane

/-- Parallel one-form evaluated in the energy direction. -/
def energyCoeff (x : Chart) :=
  D.velocity x * g.flightWeight x.2 (D.angle x) * fderiv ℝ D.angle x (0,1,0)

/-- Label derivative with respect to phase. -/
def drift (ε : ℝ) (x : Chart) : Plane :=
  ε • phaseSlope D.density D.form (labelFlux p) (x.1,ε,x.2)

/-- Elapsed time per unit phase from the energy-direction equation. -/
def clock (ε : ℝ) (x : Chart) : ℝ :=
  fderiv ℝ D.density x (0,1,0) + fderiv ℝ D.form x (0,1,0) (D.drift ε x) -
    fderiv ℝ D.energyCoeff x (1,0,D.drift ε x)

theorem energyCoeff_smooth (u : ℝ) (n : ℕ) :
    ContDiffAt ℝ n D.energyCoeff (u,2-cos θ,0) := by
  have W := (D.cw _ (D.angle_mem u) n).comp (u,2-cos θ,0)
    (f := fun x : Chart => (D.angle x,x.2)) ((D.angle_smooth u n).prodMk contDiffAt_snd)
  exact ((D.velocity_smooth u n).mul W).mul
    (((D.angle_smooth u (n+1)).fderiv_right (by simp)).clm_apply contDiffAt_const)

/-- The phase and energy derivatives of the arclength factor are
proportional to those of the angle when the launch label is fixed. -/
private theorem weight_diff (u : ℝ) :
    let x : Chart := (u,2-cos θ,0)
    let W := fun y : Chart => g.flightWeight y.2 (D.angle y)
    DifferentiableAt ℝ W x ∧ ∃ c : ℝ, ∀ s b : ℝ,
      fderiv ℝ W x (s,b,0) = c * fderiv ℝ D.angle x (s,b,0) := by
  let x : Chart := (u,2-cos θ,0)
  let F := fun y : Chart => g.flightWeight y.2 y.1
  let A := fun y : Chart => (D.angle y,2-cos θ,y.2.2)
  have df : DifferentiableAt ℝ F (A x) :=
    (D.cw _ (D.angle_mem u) 1).differentiableAt (by simp)
  have da := ((D.angle_smooth u 1).differentiableAt (by simp)).hasFDerivAt.prodMk
    ((hasFDerivAt_const (2-cos θ) x).prodMk
      ((ContinuousLinearMap.snd ℝ ℝ Plane).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × Plane))).hasFDerivAt)
  have d := df.hasFDerivAt.comp x (f := A) da
  refine ⟨d.differentiableAt,fderiv ℝ F (A x) (1,0,0),?_⟩
  intro s b
  change fderiv ℝ (F ∘ A) x (s,b,0) = _
  rw [d.fderiv,ContinuousLinearMap.comp_apply,mul_comm,← smul_eq_mul,← map_smul]
  congr 1
  ext <;> simp

private theorem density_germ (u : ℝ) :
    D.density =ᶠ[𝓝 (u,2-cos θ,(0:Plane))] fun y =>
      D.velocity y * g.flightWeight y.2 (D.angle y) * fderiv ℝ D.angle y (1,0,0) := by
  filter_upwards [(D.angle_smooth u 1).eventually (by simp)] with y hy
  have d := (hy.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y.1
    ((hasDerivAt_id' y.1).prodMk (hasDerivAt_const _ y.2))
  have e : deriv (phaseAngle (D.l y.2) (D.r y.2)) y.1 = fderiv ℝ D.angle y (1,0,0) :=
    d.deriv
  exact congrArg (fun t => D.velocity y * g.flightWeight y.2 (D.angle y) * t) e

/-- Cancellation of the mixed derivatives in the zero-drift clock.
No division by the parallel speed occurs. -/
theorem clock_zero (u : ℝ) :
    let x : Chart := (u,2-cos θ,0)
    D.clock 0 x = g.flightWeight x.2 (D.angle x) *
      (fderiv ℝ D.velocity x (0,1,0) * fderiv ℝ D.angle x (1,0,0) -
       fderiv ℝ D.velocity x (1,0,0) * fderiv ℝ D.angle x (0,1,0)) := by
  let x : Chart := (u,2-cos θ,0)
  obtain ⟨dw,c,eq⟩ := D.weight_diff u
  have ca : ContDiffAt ℝ 2 D.angle x := by simpa using D.angle_smooth u 2
  have da := ((ca.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have dv := ((D.velocity_smooth u 1).differentiableAt (by simp)).hasFDerivAt
  have de (v : Chart) := (dv.mul dw.hasFDerivAt).mul
    (da.clm_apply (hasFDerivAt_const v x))
  have du := (de (1,0,0)).congr_of_eventuallyEq (D.density_germ u)
  have db : fderiv ℝ D.energyCoeff x = _ := (de (0,1,0)).fderiv
  dsimp only
  have dz : D.drift 0 x = 0 := by simp [drift]
  change D.clock 0 x = _
  rw [clock,dz,map_zero,add_zero,du.fderiv,db]
  simp only [add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,zero_apply,map_zero,zero_add,Pi.mul_apply]
  rw [eq 0 1,eq 1 0,(ca.isSymmSndFDerivAt (by simp)).eq (0,1,0) (1,0,0)]
  ring


/-- Strict positivity through both mirrors. -/
theorem clock_pos (u : ℝ) : 0 < D.clock 0 (u,2-cos θ,0) := by
  rw [D.clock_zero u]
  apply mul_pos _ (D.phase_jacobian u)
  have h := D.near.self_of_nhds
  exact h.2.2.2.2.2.2.2.2.1 _ (phase_mem (h.2.1.trans h.2.2.1) u)

/-- Joint regularity in phase, scale, energy and label. -/
theorem clock_smooth (hh : IsHarmonic p) (hp : Seed.Fits p)
    (u : ℝ) (hu : u ∈ Icc 0 (2*π)) :
    ContDiffAt ℝ 1 (fun y : ℝ × Chart => D.clock y.2.1 (y.1,y.2.2)) (u,0,2-cos θ,0) := by
  have cr (n : ℕ) : ContDiffAt ℝ n (labelFlux p) 0 := (weight_axis_regular p n).neg
  have nz : labelFlux p 0 ≠ 0 := by simp [labelFlux,weight_axis hp]
  let x : ℝ × Chart := (u,0,2-cos θ,0)
  let X := fun y : ℝ × Chart => (y.1,y.2.2)
  have cx : ContDiffAt ℝ 1 X x := by unfold X; fun_prop
  have cs : ContDiffAt ℝ 1 (phaseSlope D.density D.form (labelFlux p)) x := by
    simpa using phaseSlope_smooth (fun v _ => D.density_smooth v)
      (fun v _ => D.form_smooth hh hp v) cr nz u hu 1
  have cd : ContDiffAt ℝ 1 (fun y => D.drift y.2.1 (X y)) x := contDiffAt_snd.fst.smul cs
  have A := ((D.density_smooth u 2).fderiv_right (m := 1) (by norm_num)).comp x cx
  have Q := ((D.form_smooth hh hp u 2).fderiv_right (m := 1) (by norm_num)).comp x cx
  have R := ((D.energyCoeff_smooth u 2).fderiv_right (m := 1) (by norm_num)).comp x cx
  exact ((A.clm_apply contDiffAt_const).add ((Q.clm_apply contDiffAt_const).clm_apply cd)).sub
    (R.clm_apply (contDiffAt_const.prodMk (contDiffAt_const.prodMk cd)))

/-- A common strictly positive lower bound throughout the whole cycle. -/
theorem clock_bound (hh : IsHarmonic p) (hp : Seed.Fits p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ q in 𝓝 ((0:ℝ),2-cos θ,(0:Plane)), ∀ u ∈ Icc 0 (2*π),
      δ < D.clock q.1 (u,q.2) ∧
      ContinuousAt (fun y : ℝ × Chart => D.clock y.2.1 (y.1,y.2.2)) (u,q) := by
  let K := fun y : ℝ × Chart => D.clock y.2.1 (y.1,y.2.2)
  let z : Chart := (0,2-cos θ,0)
  have h : ∀ᶠ w in 𝓝 ((0:ℝ),z), ∀ u ∈ Icc 0 (2*π),
      w.1 < K (u,w.2) ∧ ContinuousAt K (u,w.2) := by
    apply moving_interval (z := ((0:ℝ),z)) (l := fun _ => 0) (r := fun _ => 2*π)
      (P := fun y => y.2.1 < K (y.1,y.2.2) ∧ ContinuousAt K (y.1,y.2.2))
      (by positivity) continuousAt_const continuousAt_const
    intro u hu
    have c := D.clock_smooth hh hp u hu
    let Y := fun y : ℝ × ℝ × Chart => (y.1,y.2.2)
    have t : Tendsto Y (𝓝 (u,0,z)) (𝓝 (u,z)) := by
      exact (show Continuous Y from by unfold Y; fun_prop).tendsto _
    have ca : ContinuousAt (fun y : ℝ × ℝ × Chart => y.2.1) (u,0,z) := by fun_prop
    have cb : ContinuousAt (K ∘ Y) (u,0,z) := c.continuousAt.tendsto.comp t
    exact (ca.eventually_lt cb
      (D.clock_pos u)).and (t.eventually ((c.eventually (by simp)).mono
        (fun _ h => h.continuousAt)))
  obtain ⟨U,hU,V,hV,sub⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨δ,hd,pos⟩ := Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds hU)
    (self_mem_nhdsWithin (s := Ioi (0:ℝ))))
  exact ⟨δ,pos,Filter.eventually_of_mem hV (fun q hq => sub
    (show (δ,q) ∈ U ×ˢ V from ⟨hd,hq⟩))⟩

end PlasmaLean.Circular.Construction.Flow.PhaseData
