/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphAuditPressureR3Limit

/-! # Canonical periodic representatives of the limits -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
open Set Filter Topology Real Metric
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton

/-- Take limits of the periodic parts before adding back the full linear
terms. This preserves global period identities even off the smaller strip,
where no convergence is asserted. -/
def collect (f : ℕ → Labels) : Labels where
  X := fun z => limUnder atTop (fun n => xp (f n) z) + z.1
  W := fun z => limUnder atTop (fun n => wp (f n) z) +
    limUnder atTop (fun n => (f n).b)*z.1 + limUnder atTop (fun n => (f n).c)*z.2
  b := limUnder atTop (fun n => (f n).b)
  c := limUnder atTop (fun n => (f n).c)

def solution (H : Hamiltonian) (ω : ℝ) (g : Labels) := collect (path H ω g)

private theorem recover {s : ℝ} {f : ℕ → Angular} {g : Angular}
    (a : ComplexSteps s f) (t : ∀ z ∈ strip s, Tendsto (fun n => f n z) atTop (𝓝 (g z))) :
    WindingAudit.ConvergesOn s f g := by
  intro z hz
  have e : g =ᶠ[𝓝 z] (fun y => limUnder atTop (fun n => f n y)) := by
    filter_upwards [(strip_open s).mem_nhds hz] with y hy
    exact (t y hy).limUnder_eq.symm
  have c := WindingAudit.converges a z hz
  exact ⟨c.1.congr_of_eventuallyEq e,t z hz,by rw [e.fderiv_eq (𝕜 := ℂ)]; exact c.2.2⟩

namespace Start
variable {d : Course} {H : Hamiltonian} {g : Labels} {z : Angles}
variable (a : Start d H g)
include a

theorem periods :
    Tendsto (fun n => (path H d.ω g n).b) atTop (𝓝 (solution H d.ω g).b) ∧
    Tendsto (fun n => (path H d.ω g n).c) atTop (𝓝 (solution H d.ω g).c) :=
  ⟨seq_limit d.summable (fun n => (a.increment n).symm.first),
   seq_limit d.summable (fun n => (a.increment n).symm.second)⟩

theorem labels :
    WindingAudit.ConvergesOn (d.s/2) (fun n => (path H d.ω g n).X) (solution H d.ω g).X ∧
    WindingAudit.ConvergesOn (d.s/2) (fun n => (path H d.ω g n).W) (solution H d.ω g).W := by
  obtain ⟨bx,by'⟩ := a.periods
  constructor
  · refine recover a.steps.1 fun z hz => ?_
    have t := (WindingAudit.converges a.steps.1 z hz).2.1
    let y := limUnder atTop (fun n => (path H d.ω g n).X z)
    have h : limUnder atTop (fun n => xp (path H d.ω g n) z) = y-z.1 :=
      (t.sub_const z.1).limUnder_eq
    change Tendsto _ _ (𝓝 (limUnder atTop (fun n => xp (path H d.ω g n) z) + z.1))
    rw [h,sub_add_cancel]
    exact t
  · refine recover a.steps.2 fun z hz => ?_
    have t := (WindingAudit.converges a.steps.2 z hz).2.1
    let y := limUnder atTop (fun n => (path H d.ω g n).W z)
    have h : limUnder atTop (fun n => wp (path H d.ω g n) z) =
        y - (solution H d.ω g).b*z.1 - (solution H d.ω g).c*z.2 :=
      ((t.sub (bx.mul_const z.1)).sub (by'.mul_const z.2)).limUnder_eq
    change Tendsto _ _ (𝓝 (limUnder atTop (fun n => wp (path H d.ω g n) z) +
      (solution H d.ω g).b*z.1 + (solution H d.ω g).c*z.2))
    rw [h,sub_right_comm,sub_add_cancel,sub_add_cancel]
    exact t

theorem state (m : z ∈ strip (d.s/2)) :
    Tendsto (fun n => (path H d.ω g n).state z) atTop (𝓝 ((solution H d.ω g).state z)) := by
  obtain ⟨_,x,j⟩ := a.labels.1 z m
  obtain ⟨_,_,r⟩ := a.labels.2 z m
  have e (k : Angles) : Continuous (fun f : Angles →L[ℂ] ℂ => f k) := by fun_prop
  exact x.prodMk_nhds (((e _).continuousAt.tendsto.comp j).prodMk_nhds
    (((e _).continuousAt.tendsto.comp j).prodMk_nhds
      (((e _).continuousAt.tendsto.comp r).prodMk_nhds ((e _).continuousAt.tendsto.comp r))))

end Start

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.PressureAudit
