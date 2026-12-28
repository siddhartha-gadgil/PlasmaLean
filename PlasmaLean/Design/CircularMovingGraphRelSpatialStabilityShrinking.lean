/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityVerified

/-! # Full performance under protection of one shrinking diagnostic cut -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

open Cuts PhaseData Contract Rel.Transfer
variable {B : Set Space} {ε D F : ℝ} {σ : SI.System (Dilation.back (SI.light*Λ) ⁻¹' W)}
    {q : Survey v W B d D Λ} {electric : ℝ → ℝ → ℝ} {l' : PulseHistory 10}
    {t δ : ℝ}


theorem fits_resolution (inner : (core v.R v.z).Nonempty) :
    ∀ᶠ Λ : ℝ in atTop, Fits v (resolution (SI.light*Λ)) := by
  obtain ⟨θ,_,h⟩ := fits_small inner zero_lt_one
  have scale : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop Spatial.light_pos
  have k := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).comp scale
  filter_upwards [k.eventually (gt_mem_nhds h.1.1),
    scale.eventually (eventually_ge_atTop 1)] with Λ w p
  have s : resolution (SI.light*Λ) ≤ θ := w.le
  exact ⟨⟨Real.rpow_pos_of_pos (zero_lt_one.trans_le p) _,s.trans h.1.2⟩,
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s (by norm_num : (0:ℝ) ≤ 4))
      measureReal_nonneg).trans h.2⟩

theorem diagnosed_of_adequate {η : ℝ}
    (k : Small q x y u δ) (b : Powers q x y l')
    (bands : Bands q x y u F) (size : σ.maxCount ≤ F)
    (enough : ∀ z ∈ Ioc (0:ℝ) 1, η ≤ z → Adequate q x y u z)
    (cfg : Settings s P M P' L c) (h : Column.Shared x y M P')
    (pm : 0 ≤ P.A+10*N) (tr : Traced r u)
    (j : Observed q.tested.cuts (σ.signals (Operation.powers a.p P u)) σ.meter q.k
      (SI.light*Λ) tol electric l')
    (th : Spatial.Thermal σ a.p P u) (ha : a.Sharp)
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (ch : Continuous H) (sg : Sample.Singular L rate)
    (pl : 0 < Λ) (fit : Fits v η) (small : tol ≤ 0.021)
    (clear : ∀ z ∈ Dilation.back Λ ⁻¹' B,
      z ∈ scaledInner v Λ ∧
      z ∉ cthickening 13 (frontier (scaledInner v Λ)) ∧
      z ∉ cthickening 13 (frontier (scaledOuter v Λ))) :
    Diagnosed q η r ha l' := by
  have all (z) (hz : z ∈ Ioc (0:ℝ) 1) (e : η ≤ z ∨ Guard q η r) :
      Inventories q l' (x.reference ha) (y.reference ha) z := by
    apply k.inventories j th ha hz
    by_cases l : η ≤ z
    · exact enough z hz l
    have g := e.resolve_left l
    exact small_cut hz (le_of_not_ge l) fit.1
      (fun _ ht => g.exact fit bands.large clear tr wall ch sg pl pm cfg h ht)
  have budget : Budgeted q η r ha l' := ⟨b,fun _ ht => b.reserve ha ht,all,
    fun g => inventories_transport j.ledger.toCutBalances (fun z hz => all z hz (.inr g))⟩
  exact budget.diagnosed j th size bands small

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
