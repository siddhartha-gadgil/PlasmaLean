/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarSectorMeanLaw

/-! # Nonvanishing ungauged meridional mean for all active winding references -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species Real
open scoped RealInnerProductSpace Interval
namespace Conduction.PlanarResponse
open Planar.Line Rel.Average Rel.Collision

open Planar Planar.Kinetic
open scoped ContDiff
open Rel.Kernel Rel.Kernel.Local Rel.Kernel.Local.Reaction Column Column.Change
open Column.Change.Kato
namespace Opening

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


private theorem mean_signed_bound {Q B I h : ℝ}
    (p : 0 < h) (s : |B| = 2*Q) (small : |I/h^3-B| < Q) :
    0 < B * I ∧ Q*h^3 < |I| := by
  have d := pow_pos p 3
  have l := (abs_lt.mp small).1
  have u := (abs_lt.mp small).2
  have pos := lt_of_le_of_lt (abs_nonneg _) small
  rcases le_total 0 B with t|t
  · rw [abs_of_nonneg t] at s
    have m := (lt_div_iff₀ d).mp (show Q < I / h^3 by linarith)
    exact ⟨mul_pos (by linarith) ((mul_pos pos d).trans m),m.trans_le (le_abs_self _)⟩
  rw [abs_of_nonpos t] at s
  have m := (div_lt_iff₀ d).mp (show I / h^3 < -Q by linarith)
  rw [neg_mul] at m
  exact ⟨mul_pos_of_neg_of_neg (by linarith) (m.trans (neg_neg_of_pos (mul_pos pos d))),
    (lt_neg.mpr m).trans_le (neg_le_abs _)⟩

variable {ρ : ℝ}

theorem Prepared.mean_signal (u : Prepared w x y ε par P₀ R₀ N Q D L d₀ F hi α)
    (m : BodyMask w) (i : Fin w.n) (pi : w.amps i ≠ 0) {δ : ℝ} (pd : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ η > (0:ℝ), ∀ᶠ Λ : ℝ in atTop,
      ∀ tol, |tol| ≤ η → ∀ C,
      ∀ r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
        (fun i s => α i/s^3) w.W C Λ tol, DetectorSignal r (m.meanField) i δ h := by
  have low := relativeLower_pos w x u.pe pi 0
  filter_upwards [u.mean_precision m i (lt_min pd low),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with h l ph lt
  obtain ⟨η,e,ok⟩ := l
  refine ⟨η,e,?_⟩
  filter_upwards [ok,m.mean_ready,eventually_gt_atTop (0:ℝ)] with Λ hΛ pr pl tol b C r
  obtain ⟨j,k⟩ := lt_min_iff.mp (hΛ tol b C r)
  have ht : h ∈ Ioc (0:ℝ) 1 := ⟨ph,(show h < 1 from lt).le⟩
  obtain ⟨z,y⟩ := mean_signed_bound ht.1 (signedCoefficient_abs w x y u.pe i) k
  have supp := m.mean_reference.supp
  refine ⟨ht,j,z,y,?_,fun _ t₀ => detector_balance r _ u.pe pl pr.1 supp i t₀,
    physical_displacement r w.wall u.pe pl pr.1 supp⟩
  rw [detector_balance r _ u.pe pl pr.1 supp i
    (show h ∈ Icc (0:ℝ) 10 from ⟨ht.1.le,ht.2.trans (by norm_num)⟩),abs_neg]
  exact y

/-- The preparation tolerance and dilation threshold can be taken
simultaneously for every active winding of the same device. -/
theorem Prepared.mean_signals (u : Prepared w x y ε par P₀ R₀ N Q D L d₀ F hi α)
    (m : BodyMask w) {δ : ℝ} (pd : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ η > (0:ℝ), ∀ᶠ Λ : ℝ in atTop,
      ∀ tol, |tol| ≤ η → ∀ C,
      ∀ r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L (Sensors.radial _ d₀ F hi)
        (fun i s => α i/s^3) w.W C Λ tol,
        ∀ i, w.amps i ≠ 0 → DetectorSignal r (m.meanField) i δ h := by
  classical
  let I := {i : Fin w.n // w.amps i ≠ 0}
  obtain ⟨i,hi⟩ := w.winding_nonzero
  have inst : Nonempty I := ⟨⟨i,hi⟩⟩
  have all := eventually_all.mpr (fun j : I => u.mean_signal m j.val j.property pd)
  filter_upwards [all] with h ok
  choose η p good using ok
  obtain ⟨j,_,m⟩ := Finset.exists_min_image Finset.univ η Finset.univ_nonempty
  refine ⟨η j,p j,?_⟩
  filter_upwards [eventually_all.mpr good] with Λ z tol htol C r i pi
  let k : I := ⟨i,pi⟩
  exact z k tol (htol.trans (m k (Finset.mem_univ _))) C r


end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
