/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedCompleteCoil

/-! # Full duration, uncut sources and both energy identities -/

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


variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


open Pulse
variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₀ C₁ : ℝ}


/-- An explicit statement independent of the approximation witnesses. -/
theorem CompleteBurn.inverse_cube (b : CompleteBurn x y v H e T p)
    {α : Fin 6 → ℝ} (pos : ∀ i, 0 ≤ α i) :
    ∃ (P : Parameters) (P₀ R N Q : ℝ), P.c = c ∧ P.q = 0.01 ∧
      0 < P.A ∧ 0 < P₀ ∧ 0 < R ∧ 0 ≤ N ∧ P₀ ≤ Q ∧
      ∀ᶠ L : ℝ in atTop, Q < L ∧ ∀ᶠ Λ : ℝ in atTop,
      ∃ w U g J, Initialized v H x y e 1 P.A P₀ R Λ w U ∧
        WholePulse a.p P masses (charges e) (fun i r => α i / r^3) T L (Λ*R+T)
          (P.A+T*N) g w U (H ∘ Dilation.back Λ) J ∧ RawEnergy a.p P T L g w U J ∧
        CoilEnergy a.p P T L g w U (H ∘ Dilation.back Λ) J := by
  obtain ⟨P,P₀,R,N,Q,_,hc,hq,hp,h0,hr,hn,hQ,_,j⟩ := b
  refine ⟨P,P₀,R,N,Q,hc,hq,hp,h0,hr,hn,hQ,?_⟩
  filter_upwards [j α pos] with L h
  refine ⟨h.1,?_⟩
  filter_upwards [h.2 (max L (Rel.Collision.A+7000)) (le_max_left ..) (le_max_right ..)]
    with Λ run
  obtain ⟨r⟩ := run
  exact ⟨_,_,_,_,(r.run 0).initial,r.whole,r.raw,r.total⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
