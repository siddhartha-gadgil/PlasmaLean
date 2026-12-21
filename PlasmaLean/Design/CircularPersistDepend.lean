/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPersistNear
public import PlasmaLean.Design.CircularPersistLimit
public import PlasmaLean.Design.CircularPersistBack

/-! # Dependence of magnetic returns on the field and the launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

def Travels (V : Set Space) (B : Space → Space) (T : ℝ) (z : Plane) :=
  ∃ y : ℝ → Plane, y 0 = z ∧ back B T z = y T ∧ ∀ t ∈ Icc (-T) T,
    HasDerivAt y (speedOf B t (y t)) t ∧ point (t,y t) ∈ V ∧
    0 < angular t (B (point (t,y t)))

variable {ι : Type*} {l : Filter ι} {B : ι → Space → Space} {B₀ : Space → Space}
  {U V : Set Space} {y : ℝ → Plane} {T : ℝ}

theorem dependence (pt : 0 ≤ T) (sy : ∀ t ∈ Icc (-T) T, ContDiffAt ℝ 1 y t)
    (dy : ∀ t ∈ Icc (-T) T, HasDerivAt y (speedOf B₀ t (y t)) t) (v₀ : VacuumField U B₀)
    (ov : IsOpen V) (mu : ∀ t ∈ Icc (-T) T, point (t,y t) ∈ U)
    (mv : ∀ t ∈ Icc (-T) T, point (t,y t) ∈ V)
    (pos : ∀ t ∈ Icc (-T) T, 0 < angular t (B₀ (point (t,y t))))
    (vac : ∀ᶠ i in l, VacuumField V (B i)) (val : TendstoUniformlyOn B B₀ l V)
    (der : TendstoUniformlyOn (fun i => fderiv ℝ (B i)) (fderiv ℝ B₀) l V)
    {z : ι → Plane} (hz : Tendsto z l (𝓝 (y 0)))
    {J : ℝ → Plane →L[ℝ] Plane} (j0 : J 0 = ContinuousLinearMap.id ℝ Plane)
    (dj : ∀ t ∈ Icc (-T) T, HasDerivAt J
      ((fderiv ℝ (speedOf B₀ t) (y t)).comp (J t)) t) :
    (∀ᶠ i in l, ∀ᶠ q in 𝓝 (z i), Travels V (B i) T q) ∧
    Tendsto (fun i => back (B i) T (z i)) l (𝓝 (y T)) ∧
    Tendsto (fun i => fderiv ℝ (back (B i) T) (z i)) l (𝓝 (J T)) := by
  obtain ⟨near,r,pr,good⟩ := near_speed sy v₀ ov mu mv pos vac val der
  let w := fun i => -y 0 + z i
  have hw : Tendsto w l (𝓝 0) := by simpa [w] using hz.const_add (-y 0)
  obtain ⟨X,tr,lim,_,dl⟩ := near.returns pt j0 dj hw
  have eq : ∀ᶠ i in l, ∀ᶠ q in 𝓝 (z i),
      Travels V (B i) T q ∧ back (B i) T q = y T + X i (-y 0 + q) T := by
    filter_upwards [vac,good,tr r pr] with i vi gi ti
    have c : ContinuousAt (fun q => -y 0 + q) (z i) := by fun_prop
    filter_upwards [c.tendsto.eventually ti] with q tq
    let a := X i (-y 0 + q)
    let b := fun t => y t + a t
    have b0 : b 0 = q := by
      have e : a 0 = -y 0 + q := tq.1
      simp [b,e]
    have ok (t) (ht : t ∈ Icc (-T) T) :
        HasDerivAt b (speedOf (B i) t (b t)) t ∧ point (t,b t) ∈ V ∧
        0 < angular t (B i (point (t,b t))) := by
      obtain ⟨da,ha⟩ := tq.2 t ht
      refine ⟨?_,gi t ht (a t) (by simpa [a] using ha.le)⟩
      simpa [shifted,b,a,Pi.add_def] using (dy t ht).add da
    have path : Path (B i) T q b := by
      refine ⟨b0,fun t ht => ⟨(ok t ht).1,speed_smooth ?_ (ok t ht).2.2⟩⟩
      exact (vi.contDiffOn.contDiffAt (ov.mem_nhds (ok t ht).2.1)).of_le (by norm_num)
    exact ⟨⟨b,b0,path.back_eq pt,ok⟩,path.back_eq pt⟩
  refine ⟨eq.mono fun _ e => e.mono fun _ h => h.1,?_,?_⟩
  · have a := lim.const_add (y T)
    rw [add_zero] at a
    exact a.congr' (eq.mono fun _ e => e.self_of_nhds.2.symm)
  · apply dl.congr'
    filter_upwards [eq] with i e
    have ee : back (B i) T =ᶠ[𝓝 (z i)] fun q => y T + X i (-y 0 + q) T :=
      e.mono fun _ h => h.2
    rw [ee.fderiv_eq,fderiv_const_add,fderiv_comp_add_left (f := fun y => X i y T)]

end Persist

end PlasmaLean.Circular.Construction.Flow
