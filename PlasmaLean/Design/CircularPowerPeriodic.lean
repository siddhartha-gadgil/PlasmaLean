/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPowerLimit
public import PlasmaLean.Design.CircularPowerSlice
public import PlasmaLean.Design.CircularPowerSteps

/-! # Passing angular periods and analyticity to the limiting labels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton

open Set Real Filter Topology Metric

variable (ana : ∀ {s A : ℝ} {f : Angular},
    0 < s → 0 ≤ A → StripFunction s A f → AnalyticOnNhd ℂ f (strip s))
include ana

private theorem analytic_limit {s : ℝ} {f : ℕ → Angular} (hs : 0 < s)
    (steps : ComplexSteps s f)
    (pa : ∀ n x y, f n (x+2*π,y) - f n (x,y) = f n (2*π,0) - f n (0,0))
    (pu : ∀ n x y, f n (x,y+2*π) - f n (x,y) = f n (0,2*π) - f n (0,0))
    (X : Label) (lim : ∀ z, Tendsto (fun n => slice (f n) z) atTop (𝓝 (X z))) :
    AnalyticOnNhd ℝ X univ := by
  obtain ⟨u,su,hol,values,der⟩ := steps
  obtain ⟨g,dg,tg⟩ := strip_limit su hol values der
  have e : X = slice g := by
    funext z
    have hz : embedPoint z ∈ strip s := by simp [embedPoint,strip,hs]
    exact tendsto_nhds_unique (lim z) (Complex.continuous_re.continuousAt.tendsto.comp (tg _ hz))
  rw [e]
  have zero := tg (0,0) (by simp [strip,hs])
  apply analytic_slice ana hs dg
  · intro x y h
    have shift := tg (x+2*π,y) (by simpa [strip] using h)
    have axis := tg (2*π,0) (by simp [strip,hs])
    exact tendsto_nhds_unique ((shift.sub (tg _ h)).congr'
      (Eventually.of_forall fun n => pa n x y)) (axis.sub zero)
  · intro x y h
    have shift := tg (x,y+2*π) (by simpa [strip] using h)
    have axis := tg (0,2*π) (by simp [strip,hs])
    exact tendsto_nhds_unique ((shift.sub (tg _ h)).congr'
      (Eventually.of_forall fun n => pu n x y)) (axis.sub zero)

namespace Setup
omit ana in
theorem Sequence.analytic {q : Plan} {u : Setup q} {ω : ℝ} {w : Allowed q ω}
    {G : ℕ → Lift} (h : u.Sequence w G)
    (ana : ∀ {s A : ℝ} {f : Angular},
      0 < s → 0 ≤ A → StripFunction s A f → AnalyticOnNhd ℂ f (strip s))
    {t : ℝ} (ht : (t:ℂ) ∈ ball (0:ℂ) q.ρ) :
    (∀ X : Label, (∀ z, Tendsto (fun n => slice (G n t).X z) atTop (𝓝 (X z))) →
      AnalyticOnNhd ℝ X univ) ∧
    (∀ W : Label, (∀ z, Tendsto (fun n => slice (G n t).W z) atTop (𝓝 (W z))) →
      AnalyticOnNhd ℝ W univ) := by
  have hs : 0 < q.s/2 := by linarith [q.run.init,q.run.pos 0,q.run.room 0]
  obtain ⟨sx,sw⟩ := h.steps ht
  have sm (n) := (h.st n).smooth.smooth t ht
  refine ⟨analytic_limit ana hs sx ?_ ?_,analytic_limit ana hs sw ?_ ?_⟩
  · intro n x y
    have a := (sm n).xa 0 0
    simp only [zero_add] at a
    rw [(sm n).xa, a]
    ring
  · intro n x y
    have a := (sm n).xu 0 0
    simp only [zero_add] at a
    rw [(sm n).xu, a]
    simp
  · intro n x y
    have a := (sm n).wa 0 0
    simp only [zero_add] at a
    rw [(sm n).wa, a]
    ring
  · intro n x y
    have a := (sm n).wu 0 0
    simp only [zero_add] at a
    rw [(sm n).wu, a]
    ring

end Setup
end PlasmaLean.Circular.CoilControl.Newton
