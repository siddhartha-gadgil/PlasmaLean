/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorJoint
public import PlasmaLean.Design.CircularMovingGraphRelColumnInventorySide
public import PlasmaLean.Design.CircularMovingGraphRelCapStopControlled

/-! # Uniform exterior convergence at a translated fixed observation ball -/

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


variable {amp : ℕ → ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}


open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Average (Spacetime)
variable {h : ∀ i, Measurable (rate i)} {Λ δ ε : ℕ → ℝ}
    {k : ℕ → MaxwellGroup.Kernel} {s : Sensors} {C₀ : ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ}

variable (r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L s (Λ n) (k n) h (δ n) (amp n))

variable {A' J d : ℝ} {b : ℕ → Space} {center : Space} {Y : Pulse.Exterior.Profile}
    {V' : ℝ → Cell}

structure ReferenceCell (a : Rel.Kernel.Preparation) (s : Sensors) (P : Parameters)
    (A L : ℝ) (Y : Pulse.Exterior.Profile) (V : ℝ → Cell) : Prop where
  smooth : ∀ i, ContDiff ℝ 1 (Y i)
  compact : ∀ i, HasCompactSupport (Y i)
  radial : Radial Y
  agrees : ∀ t ∈ Icc 0 A, ⇑(V t) =ᵐ[Species.μ] value Y t
  ode : ∀ t ∈ Ioo 0 A, ∀ᵐ y ∂Species.μ, dt Y t y =
    combined P (s.theta a.p) (s.gain a.p P) t (V t) y - (P.loss+shift P)*V t y
  mem : ∀ t ∈ Icc 0 A, MemLp (⇑(V t)) 2 Species.μ
  cap : ∀ t ∈ Icc 0 A, confined L (V t)

theorem StoppedRun.exterior_cone
    (ref : ReferenceCell a s P A' L Y V') (pa : 0 ≤ A') (le : A' ≤ T)
    (hit : ∀ᶠ n in atTop, A' ≤ (r n).time) (size : d+A' < J) (pd : 0 ≤ d)
    (unit : ∀ n, (k n).UnitAt (ε n)) (pos : ∀ n, 0 < ε n)
    (lim : Tendsto ε atTop (𝓝 0)) (small : ∀ n, 0 < δ n)
    (away : ∀ᶠ n in atTop, closedBall (b n+center) (J+ε n) ⊆
      Dilation.back (Λ n) ⁻¹' away v)
    (initial : Tendsto (fun n => phaseDistance (b n) center J (r n).w Y 0) atTop (𝓝 0)) :
    ∃ Z : ℕ → ℝ, Tendsto Z atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      Near (b n) center d A' pa Y (k n) (r n).u₀ (prefixHistory le (r n).u) (r n).f (Z n) := by
  obtain ⟨D,C,hD,hC,cost⟩ := residual_cost (Lift.physical L s a.p P) (P.loss+shift P)
    (charges e) ref.smooth ref.compact
  refine ⟨_,ceilingRhs_limit (charges e) A' (P.A+A'*N) C J D L lim initial,?_⟩
  filter_upwards [hit,away,lim.eventually (gt_mem_nhds (show (0:ℝ) < J-(d+A') by linarith))]
    with n hn j g
  have cap (t : ℝ) (ht : t ∈ Icc 0 A') : ∀ᵐ z ∂ν, L < ‖z.2.2‖ → (r n).f t z = 0 :=
    ((r n).support t (Icc_subset_Icc_right hn ht)).mono fun _ o y =>
      o (fun w => y.not_ge (mem_closedBall_zero_iff.mp w))
  have budget (t : ℝ) (ht : t ∈ Icc 0 A') : P.A+t*N ≤ P.A+A'*N :=
    add_le_add_right (mul_le_mul_of_nonneg_right ht.2 (r n).source.safe.growth) _
  have m := near ((r n).full.prefix pa le) (small n) ref.smooth ref.compact ref.radial
    cost hD hC ref.agrees ref.ode cap ref.mem ref.cap
    (r n).nominal.2.2.1 (b n) center ((r n).nominal.2.2.2 _ _ j)
    (unit n) (pos n).le le_rfl (by linarith) budget (pos n)
    (show d ≤ J-ε n-A' by linarith)
  rw [(r n).full.initial] at m
  exact m

theorem ReferenceCell.vacuum {n : ℕ} {tolerance : ℝ} (run : StoppedRun v H x y e T p P P₀ R N Q L s
    (Λ n) (k n) h (δ n) tolerance) : ReferenceCell a s P A' L 0 0 := by
  refine ⟨fun _ => contDiff_const,fun _ => ?_,fun _ _ _ _ _ => rfl,
    fun _ _ => Lp.coeFn_zero ℝ 1 Species.μ, ?_, ?_, ?_⟩
  · exact HasCompactSupport.zero
  · intro t _
    simp only [Pi.zero_apply,run.source.zero]
    filter_upwards [Lp.coeFn_zero ℝ 1 Species.μ] with y j
    rw [j]; simp [dt]
  · exact fun _ _ => box_square (M:=0) ((Lp.coeFn_zero ℝ 1 Species.μ).mono fun _ a => ⟨a.ge,a.le⟩)
  · exact fun _ _ => (Lp.coeFn_zero ℝ 1 Species.μ).mono fun _ e _ => e

theorem ReferenceCell.plasma {u : ℝ} {z : Rel.Kernel.Zone a c u} {m : ℝ} {i : Inventory z}
    (cover : i.Cover m L) (hc : P.c = c) (hq : P.q = 0.01) (ha : A' ≤ 10)
    (bv : m ≤ s.v.M) (bp : m ≤ P.A)
    (fast : s.w.χ = Transfer.Window.alphaGate)
    (plateau : ∀ p ∈ closedBall (0:Space) L, s.v.χ p = 1) :
    ReferenceCell a s P A' L i.profile i.cell := by
  have box (t) (h : t ∈ Icc 0 A') : Box m (i.cell t) := by
    filter_upwards [i.cell_ae t] with y j
    rw [j]
    exact cover.density t (Icc_subset_Icc_right ha h) y
  have cap (t) (h : t ∈ Icc 0 A') : confined L (i.cell t) := by
    filter_upwards [i.cell_ae t] with y j a
    rw [j]
    exact cover.support t (Icc_subset_Icc_right ha h) y a
  refine ⟨i.smooth,i.compact,i.radial,fun t _ => i.cell_ae t,?_,fun t h => box_square (box t h),cap⟩
  intro t h
  have ht := Ioo_subset_Icc_self h
  apply i.ode hc hq (Ioo_subset_Ioo_right ha h) ((box t ht).mono bv) ((box t ht).mono bp) fast
  filter_upwards [cap t ht] with y j
  by_cases a : y.2 ∈ closedBall (0:Space) L
  · rw [plateau _ a,one_mul]
  rw [j a,mul_zero]

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
