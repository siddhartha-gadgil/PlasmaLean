/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPeaksFaces

/-! # Local inventory criteria on a sequence of shrinking or fixed widths -/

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

variable {κ : ℝ≥0} {ρ : ℝ} {time : ℕ → ℝ} {A : ℝ → ℝ → ℝ}


/-- The eventual estimate may depend on the base point. No regularity of
the threshold in this point is assumed. -/
def LocalSnapshots (r : ∀ n, MeteredRun w.v w.H x y ε par P₀ R₀ N Q L
      (Sensors.radial _ d₀ F hi) angle W (budget n) (scale n) (amp n))
    (width : ℕ → ℝ) (A : ℝ → ℝ → ℝ) : Prop :=
  ∀ {j : CurvedFace}, j = w.i ∨ j = w.o → ∀ q : AnglePoint, ∀ {K : ℝ},
    Admits K (outward w.Ψ j q) → ∀ R > (0:ℝ),
      ∀ᶠ n in atTop, ∀ z : ℝ, |z| ≤ 1 → ∀ t ∈ Icc (0:ℝ) 10,
        (∫ x in Transit.patch R z (width n),
          carriers ((r n).cells t (x+scale n • movedPoint w.Ψ j q))) ≤ width n * A R K

theorem Growing.fixed_inventory (ex : Growing r α M P)
    (bd : SheetRun.TraceBound w.v w.H w.i w.o w.Ψ D)
    (large : referenceCap (chargeUnit ε) M P D 10 par ≤ L) (p : 0 < h) :
    LocalSnapshots r (fun _ => h) snapshotCost := by
  intro j side q K a R _
  exact ex.snapshots bd large side q a R p

theorem LocalSnapshots.face (v : LocalSnapshots r width A) (he : 0 < ε)
    (pos : ∀ R K, 0 ≤ A R K) (pr : 0 < R)
    (side : j = w.i ∨ j = w.o) (l : Bands.Cover w.Ψ j R K Y)
    (pu : ∀ n, 0 < width n) (off : ∀ n, |offset n| ≤ 1)
    (tm : ∀ n, time n ∈ Icc (0:ℝ) 10) :
    ∀ᶠ n in atTop, instantFace (r n) Y R (offset n) (width n) (time n) ≤
      instantFaceCost A R K := by
  let f (i : Fin 4) n y :=
    patchRate (r n) R (offset n) (width n) (scale n • Y i y) (time n)
  have m (i n) : Measurable (f i n) := by
    have h := (rate_meas (r n) he R (offset n) (width n)).comp
      (((l.cont i).const_smul (scale n)).measurable.prodMk (measurable_const (a:=time n)))
    exact h
  have b (i n y) : f i n y ∈ Icc 0 (rateBound ε par N L R) :=
    rate_range (r n) he R (offset n) (scale n • Y i y) (time n) (pu n)
  have p (i y) : ∀ᶠ n in atTop, f i n y ≤ carrierSI * A R K / 2 := by
    obtain ⟨q,e,a⟩ := l.face i y
    filter_upwards [v side q a R pr] with n hn
    unfold f
    rw [e]
    exact from_stock (r n) (pu n) (hn _ (off n) _ (tm n))
  have c := div_nonneg (mul_nonneg carrierSI_pos.le (pos R K)) (show (0:ℝ) ≤ 2 by norm_num)
  have g (i : Fin 4) := Bands.eventual_mean (m i) (b i) c (p i)
  filter_upwards [eventually_all.mpr g] with n hn
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hn i)).trans_eq ?_
  simp [instantFaceCost,Finset.sum_const,nsmul_eq_mul,mul_add]

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
