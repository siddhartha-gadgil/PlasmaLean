/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelProductLimitIdentify
public import PlasmaLean.Design.CircularMovingGraphRelSpectrumStopped

/-! # A common physical subsequence for the full controlled channel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

namespace Reaction

open Flight.Species Rel.Transfer Mild
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped ENNReal

open Average (Spacetime)
open Mild.Pulse (XP)
open MaxwellGroup

variable {K : Set Spacetime} {T L C : ℝ} {s : Sensors} {P : Parameters}
    {q m : Fin 6 → ℝ} {ρ M N Q R δ : ℕ → ℝ} {G : ℕ → ℝ → Mild.Cell → Mild.Cell}
    {a : ∀ n, Mild.Source q T (ρ n) (M n) (N n) (Q n) (G n)}
    {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : ℕ → MaxwellGroup.Kernel} {p : 0 ≤ T} {D : ℕ → Flight.Field}
    {x₀ : ℕ → Total} {u₀ : ℕ → MaxwellGroup.State} {u : ℕ → History T} {f : ℕ → ℝ → Total}
    {F : Fin 6 → ℕ → Spacetime → Space → ℝ} {g : Fin 6 → Spacetime → Space → ℝ}
    {z : ℕ → ℕ}

/-- The sharp bounds apply on the pulse subsequence even if the weak
existence argument used only one large global density constant. -/
theorem Observations.from_limit
    (r : ∀ n, Mild.Pulse (a n) h m pm (k n) p (D n) (δ n) (R n) (x₀ n) (u₀ n) (u n) (f n))
    (box : ∀ n, M n + T*N n ≤ s.v.M) (fuel : ∀ n, M n ≤ P.A)
    (mk : MeasurableSet K) (sub : K ⊆ Mild.Pulse.slab T)
    (mf : ∀ i n, Measurable (Function.uncurry (F i n)))
    (ri : ∀ i n, Mild.Pulse.Represents T i (f n) (Function.uncurry (F i n)))
    (v : ∀ i, Mild.Pulse.LimitBox C (g i) ∧ Mild.Pulse.Convergent K L (F i ∘ z) (g i)) :
    Observations (volume.restrict K) P s L C (fun i => F i ∘ z) g := by
  apply Observations.of_pulse r box fuel mk sub mf ri (fun i => (v i).1.1) _ (fun i => (v i).2)
  intro i
  filter_upwards with y
  have d := (v i).1.2 y.1 y.2
  rw [Real.norm_of_nonneg d.1]
  exact d.2

/-- Velocity averaging for the stopped pulse gives a single subsequence
for all continuous momentum tests of the full controller and source.
The physical interpretation of each approximating cell is simultaneous. -/
theorem stopped_regional
    (r : ∀ n, Mild.Pulse (a n) h m pm (k n) p (D n) (δ n) (R n) (x₀ n) (u₀ n) (u n) (f n))
    (box : ∀ n, M n + T*N n ≤ s.v.M) (fuel : ∀ n, M n ≤ P.A)
    (fast : Continuous s.w.χ) (outer : Continuous s.v.χ)
    (ct : ∀ i, ContinuousOn (rate i) (Ioi 0)) (pr : ∀ i, ∀ v > 0, 0 ≤ rate i v)
    (pd : ∀ n, 0 < δ n) (cf : ∀ n, M n+T*N n ≤ C)
    (ca : ∀ n, ρ n*(M n+T*N n)+N n ≤ C)
    {χ : Spacetime → ℂ} (c : ContDiff ℝ ∞ χ) (kc : HasCompactSupport χ)
    (sub : tsupport χ ⊆ Mild.Pulse.slab T)
    {J : ℝ} (bd : ∀ n, (∫ x in tsupport χ, (Mild.Pulse.intensity (E (k n) p (u n))
      (B (k n) p (D n) (u n)) x)^2) ≤ J)
    (mf : ∀ i n, Measurable (Function.uncurry (F i n)))
    (fi : ∀ i n, Integrable (Function.uncurry (F i n)) volume)
    (ri : ∀ i n, Mild.Pulse.Represents T i (f n) (Function.uncurry (F i n)))
    (pl : 0 < L) (cap : ∀ n t, t ∈ Icc 0 T →
      ∀ᵐ y ∂Flight.Species.ν, y.2.2 ∉ closedBall 0 L → f n t y = 0)
    (mk : MeasurableSet K) (fk : volume K < ⊤) (one : ∀ x ∈ K, χ x = 1) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ G : Fin 6 → Spacetime → Space → ℝ,
      (∀ i, Mild.Pulse.LimitBox C (G i) ∧ Mild.Pulse.Convergent K L (F i ∘ j) (G i)) ∧
      Observations (volume.restrict K) P s L C (fun i => F i ∘ j) G ∧
      RegionalLimit (volume.restrict K) P s L (familyOf L (fun i => F i ∘ j)) (cellsOf L G) ∧
      ∀ n, ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ᵐ x : Space,
        familyOf L (fun i => F i ∘ j) n (WithLp.toLp 2 (t,x)) = atPoint (f (j n) t) x := by
  obtain ⟨j,l,G,v⟩ := Mild.Pulse.stopped_moments r ct pr pd cf ca c kc sub bd mf fi ri pl
    cap mk fk one
  have e : K ⊆ Mild.Pulse.slab T := fun x a => sub (subset_tsupport χ (by simp [one x a]))
  have o := Observations.from_limit r box fuel mk e mf ri v
  exact ⟨j,l,G,v,o,o.regional fast outer,fun n => pulse_cell
    (fun i => ri i (j n)) (cap (j n))⟩

end Reaction

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
