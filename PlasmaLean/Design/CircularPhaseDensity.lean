/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPhaseData

/-! # The action density over the complete bounce orbit -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} {g : Flow p π} {θ : ℝ}

namespace PhaseData
variable (D : PhaseData g θ)

def angle (x : ℝ × ℝ × Plane) := phaseAngle (D.l x.2) (D.r x.2) x.1

def velocity (x : ℝ × ℝ × Plane) :=
  phaseVelocity (D.l x.2) (D.r x.2) (fun t => D.G (t,x.2)) x.1

def density (x : ℝ × ℝ × Plane) :=
  D.velocity x * g.flightWeight x.2 (D.angle x) *
    deriv (phaseAngle (D.l x.2) (D.r x.2)) x.1

theorem density_eq (u : ℝ) (x : ℝ × Plane) :
    D.density (u,x) = √2 * (((D.r x-D.l x)/2)^2 * sin u ^ 2 *
      g.flightWeight x (D.angle (u,x)) * √(D.G (D.angle (u,x),x))) := by
  have da : HasDerivAt (phaseAngle (D.l x) (D.r x)) ((D.r x-D.l x)/2*sin u) u := by
    convert ((Real.hasDerivAt_cos u).const_mul ((D.r x-D.l x)/2)).const_sub
      ((D.l x+D.r x)/2) using 1
    · rfl
    · ring
  simp only [density,velocity,phaseVelocity,angle,da.deriv,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem angle_smooth (u : ℝ) (n : ℕ) :
    ContDiffAt ℝ n D.angle (u,2-cos θ,0) := by
  have L := (D.cl n).comp (f := Prod.snd) (u,2-cos θ,0) contDiffAt_snd
  have R := (D.cr n).comp (f := Prod.snd) (u,2-cos θ,0) contDiffAt_snd
  unfold angle phaseAngle
  simp only [Function.comp_def] at L R
  fun_prop

theorem angle_mem (u : ℝ) : D.angle (u,2-cos θ,0) ∈ Icc (-θ) θ := by
  have h := D.near.self_of_nhds
  have b := phase_mem (h.2.1.trans h.2.2.1) u
  rw [D.left,D.right] at b
  simpa only [angle,phaseAngle,D.left,D.right] using b

theorem density_smooth (u : ℝ) (n : ℕ) :
    ContDiffAt ℝ n D.density (u,2-cos θ,0) := by
  let z : ℝ × Plane := (2-cos θ,0)
  let T := fun x : ℝ × ℝ × Plane => (D.angle x,x.2)
  have cT : ContDiffAt ℝ n T (u,z) := (D.angle_smooth u n).prodMk contDiffAt_snd
  have L : ContDiffAt ℝ n (fun x : ℝ × ℝ × Plane => D.l x.2) (u,z) :=
    (D.cl n).comp (f := Prod.snd) (u,z) contDiffAt_snd
  have R : ContDiffAt ℝ n (fun x : ℝ × ℝ × Plane => D.r x.2) (u,z) :=
    (D.cr n).comp (f := Prod.snd) (u,z) contDiffAt_snd
  have c : ContDiffAt ℝ n (fun x : ℝ × ℝ × Plane =>
      ((D.r x.2-D.l x.2)/2)^2 * sin x.1 ^ 2) (u,z) := by fun_prop
  have mem := D.angle_mem u
  have p : (D.G ∘ T) (u,z) ≠ 0 := by
    have b := D.near.self_of_nhds.2.2.2.2.2.2.1
    exact (b (D.angle (u,z)) (by rw [D.left,D.right]; exact mem)).ne'
  rw [show D.density = fun x => √2 * (((D.r x.2-D.l x.2)/2)^2 * sin x.1 ^ 2 *
      g.flightWeight x.2 (D.angle x) * √(D.G (D.angle x,x.2))) from
    funext fun x => D.density_eq x.1 x.2]
  exact contDiffAt_const.mul ((c.mul ((D.cw _ mem n).comp (u,z) (f := T) cT)).mul
    (((D.cg _ mem n).comp (u,z) (f := T) cT).sqrt p))

theorem density_integral :
    ∀ᶠ x in 𝓝 (2-cos θ,(0:Plane)),
      (∫ u in 0..2*π, D.density (u,x)) = 2*√2*g.energyAction x := by
  filter_upwards [D.near] with x hx
  obtain ⟨ll,lo,hi,rr,eq,dg,pg,cw,_,gap⟩ := hx
  have lt := lo.trans hi
  let G := fun t => D.G (t,x)
  have cg : ContinuousOn G (Icc (D.l x) (D.r x)) :=
    fun t ht => (dg t ht).continuousAt.continuousWithinAt
  let f := fun u => D.density (u,x)
  have half : (∫ u in 0..π, f u) = √2 * g.energyAction x := by
    have act : g.energyAction x = ∫ t in D.l x..D.r x,
        g.flightWeight x t * √(g.energyGap (t,x)) := by
      apply restrict_window ll.le rr.le lt.le
      intro t ht hn
      simp only [sqrt_eq_zero_of_nonpos (le_of_not_gt (mt (gap t ht).mp hn)),mul_zero]
    unfold f
    simp_rw [D.density_eq,act,eq]
    rw [intervalIntegral.integral_const_mul,phase_integral lt cg cw pg]
    rfl
  have cf : Continuous f := by
    have a : Continuous (fun u => D.angle (u,x)) := by
      change Continuous (phaseAngle (D.l x) (D.r x))
      unfold phaseAngle
      fun_prop
    have b (u : ℝ) : D.angle (u,x) ∈ Icc (D.l x) (D.r x) := phase_mem lt u
    unfold f
    simp_rw [D.density_eq]
    exact continuous_const.mul (((continuous_const.mul (continuous_sin.pow 2)).mul
      (cw.comp_continuous a b)).mul (cg.comp_continuous a b).sqrt)
  have symm : (fun u => f (2*π-u)) = f := by
    funext u
    simp [f,D.density_eq,angle,phaseAngle]
  have other := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) f (2*π)
  rw [symm,show 2*π-π = π by ring,sub_zero] at other
  change (∫ u in 0..2*π, f u) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (cf.intervalIntegrable 0 π) (cf.intervalIntegrable π (2*π)),← other,half]
  ring

end PhaseData
end PlasmaLean.Circular.Construction.Flow
