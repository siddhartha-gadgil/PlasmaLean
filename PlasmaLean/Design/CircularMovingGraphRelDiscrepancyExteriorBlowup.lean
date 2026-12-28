/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyExteriorActual
public import PlasmaLean.Design.CircularMovingGraphRelCapDynamicsBlowup

/-! # Blow-up retaining the side of each moving sheet -/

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

variable {d : 0 ≤ P.A+T*N} {F : ℝ} {hi : Rel.Collision.A+7000 ≤ F}
    {h : ∀ i, Measurable (rate i)} {Λ δ ε : ℕ → ℝ}
    {k : ℕ → MaxwellGroup.Kernel} {S C₀ : ℝ}

open PlanarCap Rel.Mild.Pulse
variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ}

/-- Keep the launched phase limit and the actual field observations
alongside the limiting equations, for use in comparison estimates. -/
theorem StoppedRun.clear_blowup (m : MemLp H 2 volume) (ch : Continuous H)
    (far : Tendsto H (cocompact Space) (𝓝 0))
    (sing : Sample.Singular L rate) (lim : Tendsto δ atTop (𝓝 0))
    (decay : Tendsto amp atTop (𝓝 0))
    (wall : WallData v H μ p₁ p₂ β i o U V A W Ψ C₁)
    (growth : Tendsto Λ atTop atTop) (pos : ∀ n, 0 < Λ n)
    (thin : Tendsto ε atTop (𝓝 0))
    (b : LaunchCap.Bounds v H C₀)
    (r : ∀ n, StoppedRun v H x y e T p P P₀ R N Q L
      (Sensors.radial _ d F hi) (Λ n) (k n) h (δ n) (amp n))
    (unit : ∀ n, (k n).UnitAt (ε n)) (ph : ∀ n, ε n ≤ 1)
    (ct : ∀ i, ContinuousOn (rate i) (Ioi 0)) (pr : ∀ i, ∀ v > 0, 0 ≤ rate i v)
    (pd : ∀ n, 0 < δ n) (pl : 0 < L) (ps : 0 < S)
    (reach : ∀ s < S, ∀ᶠ n in atTop, s ≤ (r n).time)
    (center : ℕ → Space) :
    ∃ Y z g, ∃ (I J : Set Space) (Q₀ : Space → MaxwellGroup.Fiber) (h₀ : Space),
      Pulse.Sample (fun n => (r n).time) (fun n => (r n).f) S L
        (stopBudget P T N) center (Sensors.radial _ d F hi) P Y z g ∧
      FixedSide (Λ ∘ z) (center ∘ z) (PhaseData.core v.R v.z) I ∧
      FixedSide (Λ ∘ z) (center ∘ z) (PhaseData.core v.S v.w) J ∧
      ((∃ q w, Tendsto (reference (Λ ∘ z) (center ∘ z)) atTop (𝓝 q) ∧
        Pattern i o Ψ q w I J ∧ Q₀ = launchProfile v H q I J ∧ h₀ = H q) ∨
       (Tendsto (fun n => ‖reference Λ center (z n)‖) atTop atTop ∧
        I = ∅ ∧ J = ∅ ∧ Q₀ = 0 ∧ h₀ = 0)) ∧
      LocalDynamics (Sensors.radial _ d F hi) a.p P masses (charges e) rate S L g
        (particles x y 1 I J) Q₀ (fun _ => h₀) ∧
      (∀ b R, Tendsto (fun n => ∫ t in ball b R ×ˢ univ,
        ‖(r (z n)).w (PlanarCap.shifted (center (z n)) t) - particles x y 1 I J t‖^2 ∂ν)
          atTop (𝓝 0)) ∧
      ∀ t ∈ Ico 0 S, ∀ b R,
        ∃ V : MaxwellGroup.State, (∀ᵐ y, y ∈ ball b (R+1+t) → V y = Q₀ y) ∧
          Tendsto (fun n => localization b (R+1+t)
            (MaxwellGroup.Kernel.moved (-center (z n)) (r (z n)).u₀)) atTop
            (𝓝 (localization b (R+1+t) V)) ∧
          Response (fun n => (r n).pos.le) k (fun n => prefixHistory (r n).le (r n).u)
            center z b R t V (sourceMoment masses (charges e) L g) := by
  obtain ⟨Y,z,g,s⟩ := StoppedRun.sample b r unit ph ct pr pd pl ps reach center
  have cf (n) : P.A+(r n).time*N ≤ stopBudget P T N :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (r n).le (r n).source.safe.growth) _).trans
      (le_max_left _ _)
  obtain ⟨φ,I,J,Q₀,mon,si,so,choice,launch⟩ := clear_launch_limits (L := Λ ∘ z)
    (f := fun n => (r (z n)).base)
    (w := fun n => (r (z n)).w) (amp := amp ∘ z) (S := fun n => (r (z n)).u₀) wall b
    (growth.comp s.mono.tendsto_atTop) (fun n => pos (z n)) (center ∘ z)
    (fun n => (r (z n)).nominal) (fun n => (r (z n)).relative) (decay.comp s.mono.tendsto_atTop)
  have s' := s.subseq Rel.Transfer.Window.alphaGate_smooth.continuous
    (Rel.Transfer.Window.outerGate_smooth F).continuous mon
  have part := fun b R => (launch b R).2
  have resp : ∀ t ∈ Ico 0 S, ∀ b R,
        ∃ V : MaxwellGroup.State, (∀ᵐ y, y ∈ ball b (R+1+t) → V y = Q₀ y) ∧
          Tendsto (fun n => localization b (R+1+t)
            (MaxwellGroup.Kernel.moved (-center (z (φ n))) (r (z (φ n))).u₀)) atTop
            (𝓝 (localization b (R+1+t) V)) ∧
          Response (fun n => (r n).pos.le) k (fun n => prefixHistory (r n).le (r n).u)
            center (z ∘ φ) b R t V (sourceMoment masses (charges e) L g) := by
    intro t ht b R₁
    obtain ⟨V,j,i⟩ := (launch b (R₁+1+t)).1
    refine ⟨V,j,i,?_⟩
    exact s'.response (M:=fun _ => P.A) (b₀:=b) (r:=R₁) (V:=V)
      (src:=fun n => (r n).source.prefix (r n).le) (N:=fun _ => N)
      (ρ:=fun _ => P.loss + shift P) (P:=fun _ => Q) (R:=fun n => Λ n * R)
      (δ:=δ) (p:=fun n => (r n).pos.le) (D:=fun n => (r n).D)
      (x:=fun n => (r n).w) (Y:=fun n => (r n).u₀)
      (u:=fun n => prefixHistory (r n).le (r n).u) (fun n => (r n).pulse) ht unit thin cf i
  let z := z ∘ φ
  have s := s'
  have resp' : ∀ t ∈ Ioo 0 S, ∀ b R, 0 < R →
      ∃ V : MaxwellGroup.State, (∀ᵐ y, y ∈ ball b (R+1+t) → V y = Q₀ y) ∧
        Response (fun n => (r n).pos.le) k (fun n => prefixHistory (r n).le (r n).u)
          center z b R t V (sourceMoment masses (charges e) L g) := by
    intro t l b R _
    obtain ⟨V,v,_,j⟩ := resp t (Ioo_subset_Ico_self l) b R
    exact ⟨V,v,j⟩
  rcases choice with ⟨q,w,v,h,eq⟩|⟨y,rfl,rfl,rfl⟩
  · refine ⟨Y,z,g,I,J,Q₀,H q,s,si,so,.inl ⟨q,w,v,h,eq,rfl⟩,?_,part,resp⟩
    obtain ⟨i,j⟩ := Sample.initial_sets h
    refine StoppedRun.dynamics r s sing pd lim i j part ?_ resp'
    intro A _ b R _
    exact Transport.Background.translated (Λ := Λ ∘ z)
      (k := k ∘ z) (ε := ε ∘ z) m (growth.comp s.mono.tendsto_atTop) v ch.continuousAt
      (fun n => unit (z n)) (thin.comp s.mono.tendsto_atTop)
      (fun n => (r (z n)).background) b R A
  refine ⟨Y,z,g,∅,∅,0,0,s,si,so,.inr ⟨y,rfl,rfl,rfl,rfl⟩,?_,part,resp⟩
  refine StoppedRun.dynamics r s sing pd lim MeasurableSet.empty MeasurableSet.empty part ?_ resp'
  intro A _ b R _
  exact Transport.Background.escaping (Λ := Λ ∘ z)
    (k := k ∘ z) (ε := ε ∘ z) m (growth.comp s.mono.tendsto_atTop) y far
    (fun n => unit (z n)) (thin.comp s.mono.tendsto_atTop)
    (fun n => (r (z n)).background) b R A

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
