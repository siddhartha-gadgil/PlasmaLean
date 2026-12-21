/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularTraversal
public import PlasmaLean.Design.CircularOccupation
public import PlasmaLean.Design.CircularLorentzDerivative

/-! # First magnetic-surface contact for Lorentz ensembles -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Lorentz

open Set Matrix MeasureTheory

/-- Spatial hypotheses only on a fixed inner collar. -/
structure Geometry (a C A D width : ℝ) (B n : Vec3 → Vec3) (r : Vec3 → ℝ) : Prop where
  pos : 0 < C
  tangent : 0 ≤ A
  nonneg : 0 ≤ D
  local_data : ∀ y, r y ∈ Icc 0 width →
    B y ⬝ᵥ B y ≠ 0 ∧ 3*‖coeff a B n y‖ ≤ C ∧
    3*‖B y‖*|(B y ⬝ᵥ n y)/(B y ⬝ᵥ B y)| ≤ A*r y ∧
    ∃ (R : Vec3 →L[ℝ] ℝ) (K : Vec3 →L[ℝ] Vec3),
      HasFDerivAt r R y ∧ (∀ w, R w = w ⬝ᵥ n y) ∧
      HasFDerivAt (coeff a B n) K y ∧ 3*‖K‖ ≤ D

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

def hits (d : X → ℝ → ℝ) (H : ℝ) : Set X :=
  {x | ∃ t ∈ Icc 0 H, d x t ≤ 0}

omit [MeasurableSpace X] [BorelSpace X] in
theorem closed_hits {d : X → ℝ → ℝ} {H : ℝ}
    (h : Continuous (fun p : X × ℝ => d p.1 p.2)) : IsClosed (hits d H) := by
  have c : Continuous (fun p : X × Icc 0 H => d p.1 p.2) :=
    h.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have e : hits d H = Prod.fst '' {p : X × Icc 0 H | d p.1 p.2 ≤ 0} := by
    ext x
    constructor
    · rintro ⟨t,ht,v⟩
      exact ⟨(x,⟨t,ht⟩),v,rfl⟩
    · rintro ⟨⟨y,t⟩,hy,rfl⟩
      exact ⟨t,t.property,hy⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_le c continuous_const)

variable {a C A D width H L s M : ℝ} {B n : Vec3 → Vec3} {r : Vec3 → ℝ}

/-- The signed defining function is positive inside the cell. The ambient
flow may continue past contact. Only launches require the Lorentz law. -/
theorem first_contact {μ : Measure X} {launch : Set X}
    {φ : ℝ → X → X} {pos vel : X → Vec3}
    (geo : Geometry a C A D width B n r)
    (ha : a ≠ 0) (pl : 0 < L) (ps : 0 < s) (ph : 0 ≤ H)
    (thin : 5*(C*s/L) ≤ width)
    (ml : MeasurableSet launch) (fin : μ launch ≠ ⊤)
    (joint : Continuous (fun p : X × ℝ => r (pos (φ p.2 p.1))))
    (mp : ∀ t ∈ Icc 0 H, MeasurePreserving (φ t) μ μ)
    (init : ∀ x ∈ launch, 0 ≤ r (pos (φ 0 x)) ∧
      vel (φ 0 x) ⬝ᵥ vel (φ 0 x) ≤ s^2)
    (ode : ∀ x ∈ launch, ∀ t ∈ Icc 0 H,
      HasDerivAt (fun u => pos (φ u x)) (vel (φ t x)) t ∧
      HasDerivAt (fun u => vel (φ u x)) ((a*L) • (vel (φ t x) ⨯₃ B (pos (φ t x)))) t)
    (tube : Set X) (mt : MeasurableSet tube) (ft : μ tube ≠ ⊤)
    (covers : ∀ y, r (pos y) ∈ Icc 0 (5*(C*s/L)) → ‖vel y‖ ≤ s → y ∈ tube)
    (small : μ.real tube ≤ M*(C*s/L)) :
    (μ.restrict launch).real (launch ∩ hits (fun x t => r (pos (φ t x))) H) ≤
      M*(C*s/L) + ((5*A*C+D)*s^2/L)*H*M/3 := by
  let d (x : X) (t : ℝ) := r (pos (φ t x))
  let η := C*s/L
  let initial := launch ∩ {x | d x 0 ∈ Icc 0 (5*η)}
  let strip : Set (X × ℝ) := {p | p.1 ∈ launch ∧ d p.1 p.2 ∈ Icc 0 (5*η)}
  have ct (x : X) : Continuous (d x) := joint.comp (continuous_const.prodMk continuous_id)
  have c0 : Continuous (fun x => d x 0) := joint.comp (continuous_id.prodMk continuous_const)
  have mi : MeasurableSet initial := ml.inter (c0.measurable measurableSet_Icc)
  have ms : MeasurableSet strip :=
    (measurable_fst ml).inter (joint.measurable measurableSet_Icc)
  have pc := geo.pos
  have pa := geo.tangent
  have pd := geo.nonneg
  have pe : 0 < η := by unfold η; positivity
  have speed (x : X) (hx : x ∈ launch) : ∀ t ∈ Icc 0 H, ‖vel (φ t x)‖ ≤ s :=
    speed_bound (v := fun u => vel (φ u x)) (x := fun u => pos (φ u x))
      (B := B) (a := a) (L := L) (fun t ht => (ode x hx t ht).2) (init x hx).2 ps.le
  have slice (t : ℝ) (ht : t ∈ Icc 0 H) :
      (μ.restrict launch).real {x | (x,t) ∈ strip} ≤ M*η := by
    refine (Occupation.from_flow (mp t ht) mt ft ?_).trans small
    exact fun x hx => covers _ hx.2 (speed x hx.1 t ht)
  have mh := (closed_hits (d := d) (H := H) joint).measurableSet
  let _ : IsFiniteMeasure (μ.restrict launch) := isFiniteMeasure_restrict.mpr fin
  refine Occupation.averaged (initial := initial) (strip := strip)
    pe (by positivity) ph (ml.inter mh) mi ms (slice 0 (left_mem_Icc.mpr ph)) slice ?_
  rintro x ⟨hx,hit⟩ hi
  have start : 5*η < d x 0 := lt_of_not_ge fun le => hi ⟨hx,(init x hx).1,le⟩
  let g := corrected a L B n r (fun u => pos (φ u x)) (fun u => vel (φ u x))
  have bounds (t : ℝ) (ht : t ∈ Icc 0 H) (near : d x t ∈ Icc 0 (5*η)) :
      |g t - d x t| ≤ η ∧ DifferentiableAt ℝ g t ∧
      |deriv g t| ≤ (5*A*C+D)*s^2/L := by
    obtain ⟨hb,h₀,hA,R,K,hr,hn,hk,hD⟩ :=
      geo.local_data (pos (φ t x)) ⟨near.1,near.2.trans thin⟩
    exact collar_estimates ha pl hb (ode x hx t ht).1 (ode x hx t ht).2
      hr hn hk (speed x hx t ht) near.2 h₀ pa hA hD
  have cg : Collar (d x) g H ((C*s)/L) ((5*A*C+D)*s^2/L) :=
    ⟨fun t ht q => (bounds t ht q).1,fun t ht q => (bounds t ht q).2⟩
  obtain ⟨u,v,pu,hv,cost,mem⟩ := traversal pe (ct x) cg start hit
  exact ⟨u,v,pu,hv,cost,fun t ht => ⟨hx,mem t ht⟩⟩

end PlasmaLean.Circular.Lorentz
