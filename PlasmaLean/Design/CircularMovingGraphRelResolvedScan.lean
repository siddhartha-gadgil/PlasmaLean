/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedHigh
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyHighScan

/-! # Uniform disappearance of the high-momentum portion of retarded scans -/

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

open LaunchCap Pulse RelJump
open Rel.Kernel.Local.Reaction
variable {τ β c e T P₀ R N Q L F S C₀ : ℝ} {P : Parameters}
    {v : Device τ β} {p : 0 ≤ T} {s : Sensors} {d : 0 ≤ P.A+T*N}
    {hi : Rel.Collision.A+7000 ≤ F} {rate : Fin 6 → ℝ → ℝ}
    {h : ∀ i, Measurable (rate i)} {δ ε : ℕ → ℝ} {k : ℕ → MaxwellGroup.Kernel}
variable {Λ w : ℕ → ℝ} {pw : ∀ n, 0 < w n} {pΛ : ∀ n, 0 < Λ n} {f₀ : ℕ → Total}

open SheetRun Pulse.Retarded Pulse.Retarded.Tail
variable {A : ℝ}
variable (r : ∀ n, Run v (pw n) (pΛ n) e T p P P₀ R N Q L
      (Sensors.radial _ d F hi) (f₀ n) (k n) h (δ n))

/-- Spatial locations and observation times are unbounded a priori in
the translated coordinates. Choosing a bad sequence of centres would
contradict the local high-momentum trace on a further subsequence. -/
theorem Run.high_scan (u : Mollifier.Traces v) (bd : LaunchCap.Bounds v.v v.H C₀)
    (pt : 0 < T) (ql : Q < L) (pq : 1 ≤ Q)
    (ct : ∀ i, ContinuousOn (rate i) (Ioi 0)) (pr : ∀ i, ∀ r > 0, 0 ≤ rate i r)
    (sg : Pulse.Sample.Singular L rate)
    (large : Tendsto Λ atTop atTop) (broad : Tendsto w atTop atTop)
    (thin : Tendsto (fun n => w n / Λ n) atTop (𝓝 0))
    (unit : ∀ n, (k n).UnitAt (ε n)) (pos : ∀ n, 0 < ε n) (ph : ∀ n, ε n ≤ 1)
    (lim : Tendsto ε atTop (𝓝 0)) (small : ∀ n, 0 < δ n)
    (cells : HasCells v.a (Sensors.radial _ d F hi) P T L Q f₀)
    (st : S ≤ T) (reach : ∀ t < S, ∀ᶠ n in atTop, t ≤ (r n).time)
    (short : A ∈ Ioo 0 S) (η : ℝ) (pe : 0 < η) :
    ∀ᶠ n in atTop, ∀ y : Space, ∀ᵐ t ∂volume.restrict (Icc 0 A),
      scan Q (r n).f (doubled (k n) y) t ≤ η := by
  by_contra! bad
  obtain ⟨φ,mono,excess⟩ := extraction_of_frequently_atTop bad
  choose b fail using excess
  obtain ⟨ψ,Y,V,strict,ref,off,init⟩ := cells φ mono b
  let σ := φ ∘ ψ
  have m : Tendsto σ atTop atTop := (mono.comp strict).tendsto_atTop
  have ps := short.1.trans short.2
  have pl := (zero_lt_one.trans_le pq).trans ql
  obtain ⟨G,z,g,sample⟩ := Run.sample
    (pw:=fun n => pw (σ n)) (pΛ:=fun n => pΛ (σ n))
    (f₀:=f₀ ∘ σ) (δ:=δ ∘ σ) (k:=k ∘ σ) (ε:=ε ∘ σ)
    bd (fun n => r (σ n)) (fun _ => unit _) (fun _ => ph _)
    ct pr (fun _ => small _) pl ps (fun t ht => m.eventually (reach t ht)) (b ∘ ψ)
  have high := Run.high
    (pw:=fun n => pw (σ n)) (pΛ:=fun n => pΛ (σ n))
    (f₀:=f₀ ∘ σ) (δ:=δ ∘ σ) (k:=k ∘ σ) (ε:=ε ∘ σ)
    (fun n => r (σ n)) u bd pt ql sg (large.comp m) (broad.comp m) (thin.comp m)
    (fun _ => unit _) (fun _ => pos _) (lim.comp m) (fun _ => small _) sample
    ⟨short.1.le,short.2⟩ st pl.le ref off init 3
  have ok := Tail.high_scan (k:=k ∘ σ) (δ:=ε ∘ σ) sample short.2 strictMono_id
    high.ball (fun _ => unit _) (lim.comp m) η pe
  obtain ⟨n,t⟩ := ok.exists
  obtain ⟨_,a,j⟩ := ((fail (ψ (z n))).and_eventually t).exists
  exact a.not_ge (j _ (by simp))

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
