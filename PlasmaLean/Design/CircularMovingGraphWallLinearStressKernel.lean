/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearStressWork

/-! # Annihilation of the zero-normal graph kernel by annular work -/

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
namespace WallLinear
open WallClose

namespace Stress
open Audit

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U V D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A B G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A B G F}
    (u : WallData v H μ p q b i o U V D W Ψ C)

variable {ρ σ γ : ℝ}
    (s : ShiftCompletion (mass i o Ψ v ρ σ) (action u γ) 1)

variable (e : Strain u s) (k : Audit.Labels u s)
  (x : s.V) (w : Dilation.KineticSpace v)

/-- An annular displacement approximable by interior tests has zero work.
Only weak compactness of the bounded graph approximants is needed. -/
theorem work_approx (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) (pg : 0 < γ)
    (hr : 0 < ρ) (hs : 0 < σ)
    (law : Tractions i o Ψ W (Audit.residual u s e k x w)) (a : s.V)
    (b : InteriorApprox (Middle v) v.G (shellField v σ (s.j a))) : work u s e x w a = 0 := by
  obtain ⟨J,N,d,m⟩ := b
  have z n : WallMotion i o Ψ W 0 0 0 (J n) 0 :=
    interior_motion u contDiff_const (d n).1 (by simp) (d n).2.1
  let y (n : ℕ) : Motion i o Ψ := ⟨(0,0,0,J n),show PlasmaMotion i o Ψ 0 0 0 (J n)
    from ⟨contDiff_const,(d n).1,(z n).first,(z n).inner,(z n).outer⟩⟩
  let M := max (Load.energy (Core v) 0) (max (Load.energy (Core v) (frozen 0 v.F))
    (∫ y in Core v, fieldDiv 0 y ^ 2))
  obtain ⟨L,h⟩ := interior_cost u s pm pp pq pg hr hs M N
  have bound : ∀ᶠ n in atTop, ‖s.i (y n)‖ ≤ L := Eventually.of_forall fun n =>
    h (y n) (z n) (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))
      (d n).2.2.1 (d n).2.2.2.1 (d n).2.2.2.2
  obtain ⟨r,_,l,ne,p,tend⟩ := bounded_cluster bound
  have ae := middle_ae i u.ref.oi u.reg u.inner v.dom.oi v.dom.oo
  have eq := physical_limit (cp_middle v) ae p (fun n => (d n).1.continuous) m tend
    ((shellField v σ).comp s.j) (fun n => by
      rw [ContinuousLinearMap.comp_apply,s.lift,shell_mass hs]
      rfl)
  rw [← work_congr u s e x w hs eq]
  have zero : ∀ n, work u s e x w (s.i (y n)) = 0 := by
    intro n
    rw [work_eq u s e k x w hs]
    exact (tangential u s e k law).2.1 _ (d n).1 (funext (z n).inner) (funext (z n).outer)
  exact tendsto_nhds_unique ((tend (work u s e x w)).congr' (Eventually.of_forall zero))
    tendsto_const_nhds

/-- Zero traces on the two pressure faces suffice to kill the annular work. -/
theorem work_kernel (pm : 0 < μ) (pp : 0 < p) (pq : 0 < q) (pg : 0 < γ)
    (hr : 0 < ρ) (hs : 0 < σ)
    (ap : ApproximatesZero (Middle v) v.G)
    (law : Tractions i o Ψ W (Audit.residual u s e k x w))
    (a : s.V) (f : k.f a = 0) (g : k.g a = 0) :
    work u s e x w a = 0 := by
  apply work_approx u s e k x w pm pp pq pg hr hs law a
  apply ap
  refine ⟨e.d₂ a,e.B₂ a,(shell_strain u s e hs a).2,fun φ c => ?_⟩
  rw [shell_trace u s e k hs a c,surface_work u.reg i _ _ c.continuous,
    surface_work u.reg o _ _ c.continuous,f,g,inner_zero_left,inner_zero_left,sub_self]

end Stress
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
