/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionPlanarIntegrated

/-! # The paired metered conduction observation around one meridian -/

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
variable {r : ∀ n, MeteredRun w.v w.H x y ε par P₀ R₀ N Q L
      (Sensors.radial _ d₀ F hi) angle W (budget n) (scale n) (amp n)}

variable {X Y : Space}

/-- Angular integral of the paired physical probe. The time `T` fixes
only the integration box for the probe. Over [0,T], the normal light
cone and the tangential disk determine its entire support. -/
def meridianProbe (r : MeteredRun w.v w.H x y ε par P₀ R₀ N Q L s angle W C Λ tol)
    (T φ : ℝ) := angularSum fun s => meterPair r T (s,φ)

theorem Growing.angular (ex : Growing r α M P) (short : T ∈ Ioo (0:ℝ) 10)
    (bd : SheetRun.TraceBound w.v w.H w.i w.o w.Ψ D)
    (large : referenceCap (chargeUnit ε) M P D 10 par ≤ L) (φ : ℝ) :
    ∃ (J K : ℝ) (A : ℝ → ℝ) (G : ℝ → ℝ → ℝ),
      AngularFamily T J K A (fun s => coefficient w x y (chargeUnit ε) (s,φ))
        (fun n s => meterPair (r n) T (s,φ)) G := by
  obtain ⟨K,pK,u⟩ := ex.readings short bd large
  choose g b using u
  obtain ⟨R,pR,f⟩ := bounded_speed w.wall.reg w.i w.v.dom.inner w.wall.first φ
  obtain ⟨S,pS,k⟩ := bounded_speed w.wall.reg w.o w.v.dom.outer w.wall.last φ
  obtain ⟨H,_,h⟩ := disk_bounded
  let B := |readingCap ε par N L T H|
  let A (s : ℝ) := ‖poloidal w.Ψ w.i (s,φ)‖*K+‖poloidal w.Ψ w.o (s,φ)‖*K
  refine ⟨R*B+S*B,R*K+S*K,A,fun s => g (s,φ),short.1,by positivity,
    fun s => b (s,φ),?_,?_,?_⟩
  · intro n
    have z := (meterPair_meas (r n) T).comp
      (show Measurable (fun y : ℝ × ℝ => ((y.1,φ),y.2)) by fun_prop)
    exact z
  · intro n s hs t _
    have a₁ := (meterProbe_le (r n) (device_inner w) (T := T) (h _ _ (s,φ)) t).trans
      (le_abs_self _)
    have a₂ := (meterProbe_le (r n) (device_outer w) (T := T) (h _ _ (s,φ)) t).trans
      (le_abs_self _)
    rw [Real.norm_eq_abs] at a₁ a₂
    unfold meterPair
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (norm_nonneg _),abs_of_nonneg (norm_nonneg _)]
    exact add_le_add (mul_le_mul (f s hs) a₁ (abs_nonneg _) pR)
      (mul_le_mul (k s hs) a₂ (abs_nonneg _) pS)
  intro s hs
  exact add_le_add (mul_le_mul_of_nonneg_right (f s hs) pK)
    (mul_le_mul_of_nonneg_right (k s hs) pK)

/-- For every toroidal angle the paired three-dimensional current
observation converges in time L¹ to a continuous function. Its first
nonzero coefficient equals the signed launch impulse at unit time. -/
theorem Growing.meridian (ex : Growing r α M P) (short : T ∈ Ioo (0:ℝ) 10)
    (bd : SheetRun.TraceBound w.v w.H w.i w.o w.Ψ D)
    (large : referenceCap (chargeUnit ε) M P D 10 par ≤ L) (φ : ℝ) :
    ∃ C : ℝ, ∃ g : ℝ → ℝ,
      Reading T C (launchImpulse w x y (chargeUnit ε) 1 φ)
        (fun n => meridianProbe (r n) T φ) g := by
  obtain ⟨_,_,_,_,a⟩ := ex.angular short bd large φ
  have eq : (∫ s, coefficient w x y (chargeUnit ε) (s,φ) ∂angles) =
      launchImpulse w x y (chargeUnit ε) 1 φ := by
    rw [angles,← intervalIntegral.integral_of_le (by positivity : (0:ℝ) ≤ 2*π)]
    rfl
  rw [← eq]
  exact ⟨_,_,a.integrated⟩

end Opening

end Conduction.PlanarResponse
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
