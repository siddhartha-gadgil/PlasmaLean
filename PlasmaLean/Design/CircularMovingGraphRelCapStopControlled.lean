/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCapStopUncut
public import PlasmaLean.Design.CircularMovingGraphRelPerturbNear

/-! # Stopping smoothed pulses on a common field history -/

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

/-- A controlled winding with the common radial sensors, restricted at
the first momentum threshold. The same particles and fields also solve
the full smoothed problem before restriction. The reference launch fixes
the magnetic field. At tolerance zero it fixes the particle data as well.
Positive tolerances allow different prepared, neutral particle data. -/
structure StoppedRun (v : TraceVacuum l j A₀ B₀ D₀ E₀) (H : Space → Space)
    (x : Rel.Kernel.Zone a c 1) (y : Rel.Kernel.Zone a c 0.9) (e : ℝ)
    (T : ℝ) (p : 0 ≤ T) (P : Parameters) (P₀ R N Q L : ℝ) (s : Sensors)
    (Λ : ℝ) (k : MaxwellGroup.Kernel) (h : ∀ i, Measurable (rate i)) (δ : ℝ) (tolerance : ℝ := 0) where
  w : Total
  u₀ : MaxwellGroup.State
  base : Total
  nominal : Initialized v H x y e 1 P.A P₀ R Λ base u₀
  prepared : Prepared e P.A P₀ (Λ*R) w u₀
  relative : Perturb.Near univ tolerance base w
  D : Flight.Field
  background : ∀ t z, D.val t z = ∫ y, k.f (z-y) • (H ∘ Dilation.back Λ) y
  source : Source (charges e) T (P.loss+shift P) P.A N Q
    (combined P (s.theta a.p) (s.gain a.p P))
  u : History T
  f : ℝ → Total
  full : Pulse source h masses masses_pos k p D δ (Λ*R) w u₀ u f
  time : ℝ
  pos : 0 < time
  le : time ≤ T
  pulse : Pulse (source.prefix le) h masses masses_pos k pos.le D δ
    (Λ*R) w u₀ (prefixHistory le u) f
  stop : FirstStop T L Q (charges e) k pos.le (prefixHistory le u)
  support : ∀ t ∈ Icc 0 time, ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → f t z = 0
  sensors : s.follows a.p P (source.prefix le) h δ f
  raw : Pulse.Uncut a.p P (source.prefix le) h δ (prefixHistory le u) f w u₀

/-- Zero tolerance recovers the unmodified launch. -/
theorem StoppedRun.initial {s : Sensors} {Λ δ : ℝ} {k : MaxwellGroup.Kernel}
    {h : ∀ i, Measurable (rate i)}
    (r : StoppedRun v H x y e T p P P₀ R N Q L s Λ k h δ) :
    Initialized v H x y e 1 P.A P₀ R Λ r.w r.u₀ := by
  rw [r.relative.zero]
  exact r.nominal

/-- The winding constants precede both the stopping threshold and the
measurement radius, and all numerical approximation parameters. -/
theorem ControlledBurn.stopped (b : ControlledBurn x y v H e T p) (pt : 0 < T) :
    ∃ (P : Parameters) (P₀ R N Q : ℝ), P.c = c ∧ P.q = 0.01 ∧ 0 < P.A ∧
      0 < P₀ ∧ 0 < R ∧ 0 ≤ N ∧ P₀ ≤ Q ∧ ∃ d : 0 ≤ P.A+T*N,
      ∀ L > Q, ∀ F ≥ L, ∀ hi : Rel.Collision.A + 7000 ≤ F,
      let s := Sensors.radial (P.A+T*N) d F hi
      ∀ (Λ : ℕ → ℝ), (∀ n, 0 < Λ n) → ∀ (k : ℕ → MaxwellGroup.Kernel),
      ∀ (rate : Fin 6 → ℝ → ℝ) (h : ∀ i, Measurable (rate i)) (δ : ℕ → ℝ),
        (∀ n, 0 < δ n) →
        Nonempty (∀ n, StoppedRun v H x y e T p P P₀ R N Q L s (Λ n) (k n) h (δ n)) := by
  obtain ⟨P,P₀,R,N,Q,hc,hq,hp,h0,hr,hn,hQ,d,r⟩ := b.common
  refine ⟨P,P₀,R,N,Q,hc,hq,hp,h0,hr,hn,hQ,d,?_⟩
  intro L pl F fl hi s Λ pΛ k rate h δ pd
  apply Classical.nonempty_pi.mpr
  intro n
  obtain ⟨w,u₀,init,e₁⟩ := r (Λ n) (pΛ n)
  obtain ⟨D,bg,e₂⟩ := e₁ (k n)
  obtain ⟨z,meas⟩ := e₂ F hi
  obtain ⟨u,f,full,law⟩ := meas rate h (δ n) (pd n)
  obtain ⟨S,ps,le,run,stop,support⟩ := full.stop pt pl
  have follow : s.follows a.p P (z.prefix le) h (δ n) f :=
    fun t ht => law t (Icc_subset_Icc_right le ht)
  have cap : ∀ t ∈ Icc 0 S, P.A+t*N ≤ s.v.M :=
    fun _ ht => add_le_add_right (mul_le_mul_of_nonneg_right (ht.2.trans le) hn) _
  exact ⟨⟨w,u₀,w,init,init.1,Perturb.Near.refl _ _ le_rfl,D,bg,z,u,f,full,S,ps,le,run,stop,support,follow,
    run.uncut_stop s a.p P stop follow cap rfl (Rel.Transfer.Window.outer_plateau _ d F) fl⟩⟩

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
