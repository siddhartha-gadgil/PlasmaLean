/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSettings

/-! # First-stop solutions with one fixed smoothed coil field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

variable {τ β c ε T M R P₀ K₀ w Λ N Q L F δ C₀ : ℝ}
    {v : Device τ β} {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {P : Parameters} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    {e : ℝ} {k : MaxwellGroup.Kernel} {f₀ : Total} {u₀ : MaxwellGroup.State}

/-- A fixed pair of initial data. Smoothing the Maxwell interaction and
angular generator does not change the prepared phase density or the
smoothed field of width w. -/
structure Run (v : Device τ β) (pw : 0 < w) (pl : 0 < Λ) (e T : ℝ)
    (p : 0 ≤ T) (P : Parameters) (P₀ R N Q L : ℝ) (s : Sensors)
    (f₀ : Total) (k : MaxwellGroup.Kernel) (h : ∀ i, Measurable (rate i)) (δ : ℝ) where
  prepared : Mild.Prepared e P.A P₀ (Λ*R) f₀ (field v pw pl)
  D : Flight.Field
  background : ∀ t z, D.val t z = ∫ y, k.f (z-y) • (v.H ∘ Dilation.back Λ) y
  source : Source (charges e) T (P.loss+shift P) P.A N Q
    (combined P (s.theta v.a.p) (s.gain v.a.p P))
  u : History T
  f : ℝ → Total
  full : Pulse source h masses masses_pos k p D δ (Λ*R) f₀ (field v pw pl) u f
  time : ℝ
  pos : 0 < time
  le : time ≤ T
  pulse : Pulse (source.prefix le) h masses masses_pos k pos.le D δ
    (Λ*R) f₀ (field v pw pl) (prefixHistory le u) f
  stop : FirstStop T L Q (charges e) k pos.le (prefixHistory le u)
  support : ∀ t ∈ Icc 0 time, ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f t z = 0
  sensors : s.follows v.a.p P (source.prefix le) h δ f
  raw : Pulse.Uncut v.a.p P (source.prefix le) h δ (prefixHistory le u) f f₀ (field v pw pl)

variable {pw : 0 < w} {pl : 0 < Λ} {p : 0 ≤ T}
    {h : ∀ i, Measurable (rate i)}

theorem start_run (pt : 0 < T) (pQ : P₀ ≤ Q) (ql : Q < L)
    (pn : 0 ≤ N) (d : 0 ≤ P.A+T*N)
    (fl : L ≤ F) (hi : Rel.Collision.A+7000 ≤ F)
    (a : Mild.Prepared e P.A P₀ (Λ*R) f₀ (field v pw pl))
    (k : MaxwellGroup.Kernel) (h : ∀ i, Measurable (rate i)) (pd : 0 < δ) :
    let s := Sensors.radial _ d F hi
    Nonempty (Mild.Source (charges e) T (P.loss+shift P) P.A N Q
      (combined P (s.theta v.a.p) (s.gain v.a.p P))) →
    Nonempty (Run v pw pl e T pt.le P P₀ R N Q L s f₀ k h δ) := by
  intro s
  rintro ⟨z⟩
  let D := RelBackground.incident (incident_mem v pl) k
  obtain ⟨u,f,full⟩ := z.pulse h masses masses_pos k pt.le D pd
    (enlarge_start a.1 pQ) a.2.1 a.2.2
  obtain ⟨S,ps,le,run,stop,support⟩ := full.stop pt ql
  have follow : s.follows v.a.p P (z.prefix le) h δ f :=
    fun t ht => s.follows_of_pulse v.a.p P pn le_rfl full t (Icc_subset_Icc_right le ht)
  have cap : ∀ t ∈ Icc 0 S, P.A+t*N ≤ s.v.M :=
    fun _ ht => add_le_add_right (mul_le_mul_of_nonneg_right (ht.2.trans le) pn) _
  exact ⟨⟨a,D,incident_convolution (incident_mem v pl) k,z,u,f,full,S,ps,le,run,stop,support,follow,
    run.uncut_stop s v.a.p P stop follow cap rfl (Rel.Transfer.Window.outer_plateau _ d F) fl⟩⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
