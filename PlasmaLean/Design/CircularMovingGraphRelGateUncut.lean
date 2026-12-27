/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelGateOuter
public import PlasmaLean.Design.CircularMovingGraphRelGateRaw

/-! # Exact six-species sources and energy without an outer momentum cutoff -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species Average
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
namespace Pulse

open RelJump Rel.Transfer
open Kernel.Local.Reaction (Parameters)

variable {q : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < masses i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}


variable {e : ℝ} (s : Sensors) (b : Calibrated) (B : Parameters)
    {src : Source (charges e) T (B.loss+Sensors.shift B) B.A N P
      (combined B (s.theta b) (s.gain b B))}
    (r : Pulse src h masses masses_pos k p D δ R x₀ u₀ u f)



def ExactAt (b : Calibrated) (B : Parameters) (a : Source q T ρ M N P G)
    (h : ∀ i, Measurable (rate i)) (δ : ℝ) (f : ℝ → Total) (l : ℝ) : Prop :=
  ∀ᵐ x, ∀ᵐ y ∂Species.μ, a.net h δ l (f l) (x,y) =
    rawLaw b B (atPoint (f l) x) y + diffusion rate δ (f l) x y

include r

theorem exact_at {l F : ℝ} (hl : l ∈ Icc 0 T)
    (z : s.follows b B src h δ f) (fast : s.w.χ = Rel.Transfer.Window.alphaGate)
    (one : ∀ x, ‖x‖ ≤ F → s.v.χ x = 1)
    (d : P + (∫ t in (0:ℝ)..l, ‖charges e‖ * ‖observedE k p u t‖) ≤ F) :
    ExactAt b B src h δ f l ∧
      ∀ᵐ x, localLoss s b B (atPoint (f l) x) = rawLoss b B (atPoint (f l) x) := by

  have j := r.outer_exact s b B hl one d
  constructor
  · filter_upwards [z l hl,j] with x a c
    filter_upwards [a.2.2,s.raw_eq b B a.1 a.2.1 fast c] with y i w
    rw [i,w]
  filter_upwards [z l hl,j] with x a c
  exact s.raw_loss b B a.1 a.2.1 fast c

omit r in
def Uncut (b : Calibrated) (B : Parameters) (a : Source q T ρ M N P G)
    (h : ∀ i, Measurable (rate i)) (δ : ℝ) (u : History T) (f : ℝ → Total)
    (x₀ : Total) (u₀ : MaxwellGroup.State) : Prop :=
  (∀ t ∈ Icc 0 T, ExactAt b B a h δ f t) ∧
  (∀ t ∈ Icc 0 T, Integrable (fun x => rawLoss b B (atPoint (f t) x)) ∧
    0 ≤ ∫ x, rawLoss b B (atPoint (f t) x)) ∧
  ContinuousOn (fun t => ∫ x, rawLoss b B (atPoint (f t) x)) (Icc 0 T) ∧
  ∀ t : MaxwellGroup.Window T,
    ‖u t‖^2/2 + moment (energy masses) t (f t) +
      (∫ v in (0:ℝ)..t.val, ∫ x, rawLoss b B (atPoint (f v) x)) =
      launchEnergy x₀ u₀

theorem uncut {F : ℝ} (z : s.follows b B src h δ f)
    (cap : ∀ t ∈ Icc 0 T, B.A+t*N ≤ s.v.M)
    (fast : s.w.χ = Rel.Transfer.Window.alphaGate)
    (one : ∀ x, ‖x‖ ≤ F → s.v.χ x = 1)
    (d : P + T * acceleration k (charges e) x₀ u₀ ≤ F) :
    Uncut b B src h δ u f x₀ u₀ := by
  have i t (ht : t ∈ Icc 0 T) := r.exact_at s b B ht z fast one
    ((add_le_add_right (r.envelope_bound s b B cap ht) _).trans d)
  have j t (ht : t ∈ Icc 0 T) : (∫ x, rawLoss b B (atPoint (f t) x)) =
      ∫ x, localLoss s b B (atPoint (f t) x) :=
    (integral_congr_ae (i t ht).2).symm
  refine ⟨fun t ht => (i t ht).1,fun t ht => ?_,
    (r.controlled_continuous s b B cap).congr j,fun t => ?_⟩
  · rw [j t ht]
    exact ⟨(r.loss_integral s b B ht (cap t ht)).1.congr (i t ht).2,
      r.controlled_loss s b B ht (cap t ht)⟩
  have a : uIcc 0 t.val ⊆ Icc 0 T := by
    rw [uIcc_of_le t.property.1]
    exact Icc_subset_Icc_right t.property.2
  rw [intervalIntegral.integral_congr (fun l hl => j l (a hl))]
  exact r.controlled_balance s b B cap t

end Pulse
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
