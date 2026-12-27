/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInteriorTrack
public import PlasmaLean.Design.CircularShellClose
import all PlasmaLean.Design.CircularMovingGraphInteriorCone

/-! # Uniform convergence of perturbed suspensions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric


namespace InteriorSeed
variable {p : Poly} (s : InteriorSeed p)

theorem suspension_near (hh : IsHarmonic p) {H I : ℝ → ℝ} {α ε : ℝ}
    (ah : AnalyticOnNhd ℝ H univ) (ai : AnalyticOnNhd ℝ I univ)
    (eq : ∀ t, I t = s.f (H t))
    (phase : ∀ t, s.d.chart.C (H t,I t) = s.d.Z (t+α)) (pe : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ B in fields (target p) s.region,
      ∀ {η : ℝ} {Y : ℝ → Plane}, LiftCurve (s.lift B) H I s.d.Ω η Y → η ≤ δ →
      let Z := s.d.chart.C ∘ Y
      let R := sweepR B Z s.d.Ω s.d.k
      let z := sweepZ B Z s.d.Ω s.d.k
      ∀ x t, dist ((R x t-1,z x t) : Plane) (s.R (x-α) t-1,s.z (x-α) t) < ε := by
  let g := fun t => (H t,I t)
  let J := fun t => (t,g t)
  have cg : Continuous g := ah.continuous.prodMk ai.continuous
  have cj : Continuous J := continuous_id.prodMk cg
  have vac : VacuumField domain (target p) := toroidal_vacuum 2 p hh
  let P := fun (B : Space → Space) (q : ℝ × Plane) => ∀ t ∈ Icc (-(2*π)) (2*π),
    dist (track B (s.d.chart.C q.2) t) (s.F.u (s.d.Z (q.1+α)) t) < ε
  have ev : ∀ a ∈ J '' Icc (0:ℝ) (2*π), ∀ᶠ i in fields (target p) s.region ×ˢ 𝓝 a,
      P i.1 i.2 := by
    rintro _ ⟨x,_,rfl⟩
    let l := fields (target p) s.region ×ˢ 𝓝 (J x)
    have tx : Tendsto (fun i => i.2.1) l (𝓝 x) := continuousAt_fst.tendsto.comp tendsto_snd
    have tz : Tendsto (fun i => i.2.2) l (𝓝 (g x)) := continuousAt_snd.tendsto.comp tendsto_snd
    have ti : Tendsto Prod.fst l (fields (target p) s.region) := tendsto_fst
    have val : TendstoUniformlyOn Prod.fst (target p) l s.region :=
      Metric.tendstoUniformlyOn_iff.mpr fun e h =>
        ti.eventually (Metric.tendstoUniformlyOn_iff.mp fields_val e h)
    have der : TendstoUniformlyOn (fun z => fderiv ℝ z.1) (fderiv ℝ (target p)) l s.region :=
      Metric.tendstoUniformlyOn_iff.mpr fun e h =>
        ti.eventually (Metric.tendstoUniformlyOn_iff.mp fields_der e h)
    obtain ⟨_,_,_,_,chart⟩ := signed_chart s.d
    have m : g x ∈ strip s.d := s.ins (by simpa [g,band,eq] using s.rad)
    have c := (chart _ m).1.continuousAt
    have cm : s.d.chart.C (g x) = s.d.Z (x+α) := phase _
    have z₁ : Tendsto (fun i => s.d.chart.C i.2.2) l (𝓝 (s.d.Z (x+α))) := by
      rw [← cm]
      exact c.tendsto.comp tz
    have z₂ : Tendsto (fun i => s.d.Z (i.2.1+α)) l (𝓝 (s.d.Z (x+α))) :=
      s.d.smooth.continuous.continuousAt.tendsto.comp (tx.add_const α)
    have path := seed_path s.F (s.launch (x+α))
    have o := orbit s.d s.tor s.launch (x+α)
    have u := fun t ht => s.tor.in_domain (o t ht).1
    have v := fun t ht => self_subset_thickening s.pd _ (o t ht).1
    have pos := fun t ht => (o t ht).2
    have a := track_near (half_pos pe) path vac isOpen_thickening u v pos
      (ti.eventually fields_vac) val der z₁
    have fixed {E : Type} [MetricSpace E] (f : Space → E) :
        TendstoUniformlyOn (fun _ => f) f l domain :=
      Metric.tendstoUniformlyOn_iff.mpr fun e h =>
        Eventually.of_forall fun _ _ _ => by simpa using h
    have b := track_near (half_pos pe) path vac vac.isOpen u u pos
      (Eventually.of_forall fun _ => vac) (fixed _) (fixed _) z₂
    filter_upwards [a,b] with i a' b' t ht
    have k := b' t ht
    rw [track_eq (seed_path s.F (s.launch _)) ht] at k
    exact (dist_triangle_right _ _ _).trans_lt ((add_lt_add (a' t ht) k).trans_eq (add_halves ε))
  obtain ⟨δ,pδ,near⟩ := compact_tube (P := P) (isCompact_Icc.image cj) ev
  refine ⟨δ,pδ,?_⟩
  filter_upwards [near] with B h
  intro η Y curve small Z R z x t
  have per : Function.Periodic (fun y => P B (y,Y y)) (2*π) := by
    intro y
    simp only [P,curve.2.1,(chart_periodic s.d _).1,add_right_comm y (2*π),s.d.per (y+α)]
  have all (y) : P B (y,Y y) := by
    obtain ⟨n,hn,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos y 0
    rw [zero_add] at hn
    rw [← per.sub_zsmul_eq n (x := y)]
    apply h _ (mem_image_of_mem J (Ico_subset_Icc_self hn))
    simpa [Prod.dist_eq,J,g,pδ.le] using ((curve.2.2.2.2 (y - n • (2*π))).1.trans small)
  have b := all (s.d.k*t-x-turnAngle t*(s.d.Ω/(2*π))) (turnAngle t)
    (Ioo_subset_Icc_self (turn_open t))
  simp only [R,z,Z,sweepR,sweepZ,suspend,s.d.radial,s.d.height,Flow.suspend,
    Function.comp_apply,add_sub_cancel_left,Prod.mk.eta]
  rw [show s.d.k*t-(x-α)-turnAngle t*(s.d.Ω/(2*π)) =
    s.d.k*t-x-turnAngle t*(s.d.Ω/(2*π))+α by ring]
  exact b

end InteriorSeed
end Persist
end PlasmaLean.Circular.Construction.Flow
