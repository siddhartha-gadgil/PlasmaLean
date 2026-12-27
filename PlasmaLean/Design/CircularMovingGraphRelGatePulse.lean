/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMildUniform
public import PlasmaLean.Design.CircularMovingGraphRelGateLaw

/-! # The regularized pressure-controlled burn on the original winding -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel



open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
  {μ τ b : ℝ} {a : Preparation} {c : ℝ} {H : Space → Space}


open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (growth shift reach)

variable {x : Zone a c 1} {y : Zone a c 0.9} {e : ℝ} {v : TraceVacuum l j A B D E}

def ControlledRuns (s : Sensors) (b : Rel.Calibrated) (P : Parameters) {N Q T : ℝ}
    (z : Source (charges e) T (P.loss+shift P) P.A N Q (combined P (s.theta b) (s.gain b P)))
    (p : 0 ≤ T) (H : Space → Space) (R : ℝ) (w : Total) (x₀ : MaxwellGroup.State) :=
  ∀ k : MaxwellGroup.Kernel, ∃ D : Rel.Flight.Field, (∀ t x, D.val t x = ∫ y, k.f (x-y) • H y) ∧
    ∀ rate : Fin 6 → ℝ → ℝ, ∀ h : ∀ i, Measurable (rate i), ∀ δ > 0, ∃ u f,
      Rel.Mild.Pulse z h masses masses_pos k p D δ R w x₀ u f ∧ s.follows b P z h δ f

/-- Normalized launch and incident coefficient. The common phase ceiling and
the intrinsic gain radius precede the outer measurement radius, the dilation,
the Maxwell kernel, the angular rate law and the jump step. -/
def ControlledBurn (x : Zone a c 1) (y : Zone a c 0.9) (v : TraceVacuum l j A B D E)
    (H : Space → Space) (e T : ℝ) (p : 0 ≤ T) : Prop :=
  ∃ (P : Parameters) (P₀ R N Q : ℝ), P.c = c ∧ P.q = 0.01 ∧ 0 < P.A ∧
    0 < P₀ ∧ 0 < R ∧ 0 ≤ N ∧ P₀ ≤ Q ∧
    ∃ d : 0 ≤ P.A+T*N, ∀ F, ∀ g : Rel.Collision.A + 7000 ≤ F,
    let s := Sensors.radial (P.A+T*N) d F g
    ∃ z : Source (charges e) T (P.loss+shift P) P.A N Q
      (combined P (s.theta a.p) (s.gain a.p P)),
    ∀ L, 0 < L → ∃ w u₀, Initialized v H x y e 1 P.A P₀ R L w u₀ ∧
      ControlledRuns s a.p P z p (H ∘ Dilation.back L) (L*R) w u₀

theorem UnifBurn.controlled (j : UnifBurn x y v H e 1) (T : ℝ) (p : 0 ≤ T) :
    ControlledBurn x y v H e T p := by
  obtain ⟨M,P₀,R,m,r,d,z⟩ := j
  let P : Parameters := ⟨c,0.01,M,x.fit,by norm_num,m.le⟩
  obtain ⟨N₀,P₁,n,q,h⟩ := z P rfl rfl
  let N := N₀ + growth a.p P
  have np : 0 ≤ N := add_nonneg n (Sensors.growth_nonneg a.p P)
  have l : 0 ≤ P.A+T*N := add_nonneg m.le (mul_nonneg p np)
  refine ⟨P,P₀,R,N,max P₁ reach,rfl,rfl,m,r,d,np,q.trans (le_max_left _ _),l,?_⟩
  intro F g
  let s := Sensors.radial (P.A+T*N) l F g
  obtain ⟨a₀,h₀⟩ := h (s.theta a.p) _ _ _ _ (s.term a.p P e) T p
  refine ⟨a₀,?_⟩
  intro L pl
  obtain ⟨w,u₀,i,h₁⟩ := h₀ L pl
  refine ⟨w,u₀,i,?_⟩
  intro k
  obtain ⟨D,eq,u⟩ := h₁ k
  refine ⟨D,eq,?_⟩
  intro rate hrate δ pos
  obtain ⟨E,f,r,_⟩ := u rate hrate δ pos
  exact ⟨E,f,r,s.follows_of_pulse a.p P np le_rfl r⟩

def ControlledWall (a : Preparation) (μ b : ℝ) : CoilRequirement :=
  fun v H => KineticWall a μ b v H ∧
    ∀ {c : ℝ} (x : Zone a c 1) (y : Zone a c 0.9), ∀ e,
      ControlledBurn x y v H e 10 (by norm_num)

/-- One winding and one calibrated preparation with homogeneous cell
comparisons and the ten-unit controlled regularized evolution. -/
theorem coil_controlled (μ τ b : ℝ) (hp : 0 < μ) (pt : 0 < τ) (pb : 0 < b) :
    ∃ a : Preparation, a.Sharp ∧
      (∀ c ∈ Icc (52000:ℝ) 52002, ∃ x : Zone a c 1, ∃ y : Zone a c 0.9,
        Homogeneous x ∧ Homogeneous y) ∧
      WeakCoilFamily μ 512696.52288 461426.870592 τ (ControlledWall a μ b) := by
  obtain ⟨a,h,z,r⟩ := coil_uniform μ τ b hp pt pb
  refine ⟨a,h,z,r.mono ?_⟩
  intro K l j A B D E v H g
  exact ⟨g.1,fun {_} x y e => (g.2 x y e 1 zero_lt_one).controlled 10 (by norm_num)⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
