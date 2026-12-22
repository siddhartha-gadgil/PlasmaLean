/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallBarrierEndpoints
public import PlasmaLean.Design.CircularWallClockReference

/-! # Uniform first derivative control of a nearby suspended clock section -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist




namespace ClockFace

open RotationSeries Filter Topology

variable (i : ClockFace) {V : Set Space} {ω : ℝ} {Y : ℝ → Plane}

private def clockTravel (q : ℝ × Plane) :=
  point (q.1,track i.Y (i.sectionChart q.2) q.1)

private theorem clock_chart (sw : Sweep (track i.Y) (i.sectionChart ∘ Y) (ω/(2*π)) i.Y)
    {q : Plane} (hq : q ∈ box) :
    sweptMap i.Y (i.sectionChart ∘ Y) ω 0 =ᶠ[𝓝 q] timeChart i.clockTravel 0 ω Y := by
  filter_upwards [continuousAt_snd.eventually (isOpen_Ioo.eventually_mem (box_time hq))] with p hp
  unfold sweptMap torusMap timeChart clockTravel
  dsimp only
  rw [sw.chart _ _ hp,cyl_position]
  have e : labelLin 0 ω p = (0:ℤ)*p.2-p.1-p.2*(ω/(2*π)) := by
    simp [labelLin]
    ring
  rw [e]
  rfl

private theorem clock_regular (sw : Sweep (track i.Y) (i.sectionChart ∘ Y) (ω/(2*π)) i.Y)
    (q : Plane) (hq : q ∈ box) :
    ContDiffAt ℝ 1 i.clockTravel (q.2,Y (labelLin 0 ω q)) := by
  let t := labelLin 0 ω q
  let p := (q.2,Y t)
  have a : ContDiffAt ℝ 1 (fun w : ℝ × Plane => (i.sectionChart w.2,w.1)) p :=
    ((i.sectionChart_analytic _ trivial).contDiffAt.comp p contDiffAt_snd).prodMk contDiffAt_fst
  have b : ContDiffAt ℝ 1 (fun y : Plane × ℝ => track i.Y y.1 y.2) (i.sectionChart (Y t),q.2) :=
    (sw.smooth t _ (box_time hq)).contDiffAt
  exact point_smooth.contDiffAt.comp p (contDiffAt_fst.prodMk
    (b.comp p a (g := fun y : Plane × ℝ => track i.Y y.1 y.2)))

theorem clock_close (pos : ∀ a u, 0 < i.R a u)
    (vac : VacuumField V i.Y) (sub : range i.toTestFace.map ⊆ V)
    (δ : ℝ) (pd : 0 < δ) :
    ∃ d : ℝ, 0 < d ∧ ∀ k τ β Y, τ < d → ClockLaunch i V k τ β Y →
      SweptTorus V i.Y (i.sectionChart ∘ Y) (2*π*β) 0 →
      C1Move (sweptMap i.Y i.sectionCurve (2*π*i.ω) 0)
        (sweptMap i.Y (i.sectionChart ∘ Y) (2*π*β) 0) δ := by
  have ty := i.clock_reference pos vac sub
  let A := fun t : ℝ => ((t,0):Plane)
  have eq : i.sectionChart ∘ A = i.sectionCurve := funext fun t => i.sectionChart_zero t
  have cy : ContDiff ℝ 1 A := contDiff_id.prodMk contDiff_const
  have da (t : ℝ) : deriv A t = (1,0) :=
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0:ℝ))).deriv
  have sy : Sweep (track i.Y) (i.sectionChart ∘ A) (2*π*i.ω/(2*π)) i.Y := by
    rw [eq,mul_div_cancel_left₀ _ two_pi_pos.ne']
    exact clock_sweep vac i.sectionCurve_analytic
      (fun x => (i.section_travel pos vac sub x).1) (fun x => (i.section_travel pos vac sub x).2)
  obtain ⟨ε,pe,sm⟩ := time_close cy (isCompact_Icc.prod isCompact_Icc)
    (i.clock_regular sy) pd
  refine ⟨min ε (ε/(2*π)),lt_min pe (div_pos pe two_pi_pos),?_⟩
  intro k τ β Z lt launch tz
  obtain ⟨_,_,near,az,_,_,cl,_,tr⟩ := launch
  obtain ⟨lt₁,lt₂⟩ := lt_min_iff.mp lt
  have sz : Sweep (track i.Y) (i.sectionChart ∘ Z) (2*π*β/(2*π)) i.Y := by
    rw [mul_div_cancel_left₀ _ two_pi_pos.ne']
    exact clock_sweep vac (fun x _ => (i.sectionChart_analytic _ trivial).comp (az x trivial))
      (fun x => (tr x).1) (fun x => (tr x).2)
  have freq : |2*π*β-2*π*i.ω| < ε := by
    rw [← mul_sub,abs_mul,abs_of_pos two_pi_pos,mul_comm]
    exact (lt_div_iff₀ two_pi_pos).mp (near.trans lt₂)
  have close (t) : dist (Z t) (A t) < ε ∧ dist (deriv Z t) (deriv A t) < ε := by
    rw [da]
    exact ⟨(cl t).1.trans_lt lt₁,(cl t).2.trans_lt lt₁⟩
  rw [← eq] at ty ⊢
  apply move_box ty.2.2.2.2.1 tz.2.2.2.2.1
  intro q hq
  have hy := i.clock_chart sy hq
  have hz := i.clock_chart sz hq
  change ‖sweptMap i.Y (i.sectionChart ∘ Z) (2*π*β) 0 q -
    sweptMap i.Y (i.sectionChart ∘ A) (2*π*i.ω) 0 q‖ ≤ δ ∧
    ‖fderiv ℝ (sweptMap i.Y (i.sectionChart ∘ Z) (2*π*β) 0) q -
      fderiv ℝ (sweptMap i.Y (i.sectionChart ∘ A) (2*π*i.ω) 0) q‖ ≤ δ
  rw [hy.eq_of_nhds,hz.eq_of_nhds,hy.fderiv_eq,hz.fderiv_eq]
  exact sm freq az.contDiff close (i.clock_regular sz) q hq

end ClockFace
end Persist

end PlasmaLean.Circular.Construction.Flow
