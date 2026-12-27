/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedCoil
public import PlasmaLean.Design.CircularMovingGraphAngleTest

/-! # Inverse-cube angular diffusion on the unsmoothed winding -/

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

/-- Each species may have its own nonnegative coefficient. Zero gives
collisionless angular dynamics for that species. -/
theorem ShortBurn.inverse_cube (b : ShortBurn x y v H e T)
    {α : Fin 6 → ℝ} (pos : ∀ i, 0 ≤ α i) :
    ∃ (P : Parameters) (P₀ R N Q : ℝ), P.c = c ∧ P.q = 0.01 ∧
      0 < P.A ∧ 0 < P₀ ∧ 0 < R ∧ 0 ≤ N ∧ P₀ ≤ Q ∧
      ∀ L > Q, ∃ S ∈ Ioc 0 T, ∀ᶠ Λ : ℝ in atTop,
      ∃ w U g J, Initialized v H x y e 1 P.A P₀ R Λ w U ∧
        WholePulse a.p P masses (charges e) (fun i r => α i / r^3) S L (Λ*R+S)
          (P.A+T*N) g w U (H ∘ Dilation.back Λ) J ∧ RawEnergy a.p P S L g w U J ∧
        CoilEnergy a.p P S L g w U (H ∘ Dilation.back Λ) J := by
  obtain ⟨P,P₀,R,N,Q,hc,hq,hp,h0,hr,hn,hQ,d,j⟩ := b
  refine ⟨P,P₀,R,N,Q,hc,hq,hp,h0,hr,hn,hQ,?_⟩
  intro L pl
  let r (i : Fin 6) (x : ℝ) := α i / x^3
  have m (i) : Measurable (r i) := by unfold r; fun_prop
  have u (i) : ContinuousOn (r i) (Ioi 0) :=
    continuousOn_const.div (continuousOn_id.pow 3)
      fun _ h => pow_ne_zero _ (mem_Ioi.mp h).ne'
  obtain ⟨S,ps,h⟩ := j L pl r m u (fun i _ px => div_nonneg (pos i) (pow_nonneg px.le _))
    (fun i => ⟨α i,Bath.AngleTest.inverse_cube _ (pos i)⟩)
  refine ⟨S,ps,?_⟩
  filter_upwards [h] with Λ law
  obtain ⟨w,U,g,J,init,_,whole,_,energy,total,_⟩ :=
    law (max L (Rel.Collision.A+7000)) (le_max_left _ _) (le_max_right _ _)
  exact ⟨w,U,g,J,init,whole,energy,total⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
