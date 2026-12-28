/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBandsMean

/-! # A bound independent of the offset after averaging over one sheet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval NNReal
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening
open Conduction.Transit Conduction.Bands GraphMetric.Cuts MeteredRun

variable {T e M P D Z L : ℝ} {d : Calibrated} {par : Parameters}
    {angle : Fin 6 → ℝ → ℝ} {H : ℝ → Space} {l r₀ : Seed (charges e)}
    {h C R U : ℝ} {z : ℝ × ℝ} {v : ℝ} {i : Fin 6}

open Pulse Pulse.Discrepancy Pulse.Discrepancy.Rays Pulse.Discrepancy.Rays.Maxwell
open Column.Sheet CoilControl MaxwellGroup RelBackground
open Rel.Transfer (Sensors)
open Spatial
variable {τ b c ε P₀ R₀ N Q Λ tol : ℝ} {s : Sensors}
    {w : Device τ b} {x : Zone w.a c 1} {y : Zone w.a c 0.9}
    {W : Set Space} {Ψ : Space ≃ₜ Space} {j : CurvedFace} {q : AnglePoint}


variable {amp scale budget : ℕ → ℝ} {α : Fin 6 → ℝ}
    {d₀ : 0 ≤ par.A + 10*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}

variable {r : ∀ n, MeteredRun w.v w.H x y ε par P₀ R₀ N Q L
      (Sensors.radial _ d₀ F hi) angle W (budget n) (scale n) (amp n)}


variable {K : ℝ} {Y : Fin 4 → ℝ → Space} {offset width : ℕ → ℝ}


def faceCost (R K : ℝ) := 4 * (2*π*(patchCost R K + 1) + 1)

theorem faceCost_pos (R K : ℝ) : 0 < faceCost R K := by
  have p := patchCost_pos R K
  unfold faceCost
  positivity

theorem Growing.face_bound (ex : Growing r α M P) (he : 0 < ε)
    (pr : 0 < R) (bd : SheetRun.TraceBound w.v w.H w.i w.o w.Ψ D)
    (large : referenceCap (chargeUnit ε) M P D 10 par ≤ L)
    (side : j = w.i ∨ j = w.o) (l : Bands.Cover w.Ψ j R K Y)
    (pu : ∀ n, 0 < width n) (hu : Tendsto width atTop (𝓝 0))
    (off : ∀ n, |offset n| ≤ 1) :
    ∀ᶠ n in atTop, faceAverage (r n) Y R (offset n) (width n) ≤ faceCost R K := by
  let f (i : Fin 4) n v :=
    patchCharge (r n) R (offset n) (width n) 10 (scale n • Y i v)
  have m (i n) : Measurable (f i n) :=
    (patchCharge_meas (r n) he _ _ _ _).comp
      ((l.cont i).const_smul (scale n)).measurable
  have b (i n v) : f i n v ∈ Icc 0 (10*rateBound ε par N L R) := by
    refine ⟨patchCharge_nonneg (r n) _ _ _ _ (pu n),?_⟩
    simpa only [sub_zero,f,patchCharge] using passage_interval (r n) he R (offset n)
      (scale n • Y i v) (pu n) 0 10 (by norm_num)
  have p (i v) : ∀ᶠ n in atTop, f i n v ≤ patchCost R K + 1 := by
    obtain ⟨q,e,a⟩ := l.face i v
    obtain ⟨h,ph,r⟩ := ex.closing he pr bd large side q a
    filter_upwards [r,hu.eventually_le_const ph] with n hn w
    unfold f
    rw [e]
    exact hn _ (off n) _ ⟨pu n,w⟩
  have c := (patchCost_pos R K).le.trans (le_add_of_nonneg_right zero_le_one)
  have g (i : Fin 4) := Bands.eventual_mean (m i) (b i) c (p i)
  filter_upwards [eventually_all.mpr g] with n hn
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hn i)).trans_eq ?_
  simp [faceCost,Finset.sum_const,nsmul_eq_mul,mul_add]
end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
