module

public import SpectralRegularisation.Implementation.RootRecurrentWeightedPhaseWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPencilGeometryWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPencilExecutionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8000
namespace NLARootRecurrentPhase
open Matrix DeterministicSpectralRegularisation NLARootFirstIndividualPencil NLARootLiteralFirstSelection
open scoped Matrix.Norms.L2Operator

structure PencilFrame (n : ℕ) (a f : MachineState) : Prop where
  dimension : f.indices 0=n
  radius : f.registers 106180=a.registers 106180
  p_live : f.indices 126150+2*(n+1)≤f.indices 31
  q_live : f.indices 126152+2*(n+1)≤f.indices 31
  node_live : f.indices 120004+2*n≤f.indices 31
  frontier : f.indices 31=liveEnd n (a.indices 31)
  grows : a.indices 31≤f.indices 31
  kept : ∀ (i : ℕ), 90000 ≤ i → (i < 116060 ∨ 116093 ≤ i) → (i < 126000 ∨ 126200 ≤ i) → f.indices i=a.indices i
  memory : ∀ (x : ℕ), x < a.indices 31 → f.memory x=a.memory x

theorem pencil_frame {n ticks : ℕ} (a f : MachineState) (nd : a.indices 0=n)
    (live : a.indices 120004+2*n≤a.indices 31) (xspan : a.indices 110012+2*n≤a.indices 31)
    (yspan : a.indices 110013+2*n≤a.indices 31) (nn : ∀ i : Fin n,‖nodes n a i‖≤2)
    (ex : execute NLARootFirstIndividualPencil.program ticks {a with pc:=0}=some f)
    (hh : Halted NLARootFirstIndividualPencil.program f) : PencilFrame n a f := by
  let a0:={a with pc:=0}
  obtain ⟨t,j,c,k,run,halt,_,hc,hp⟩:=actual_execution n a0 rfl nd live xspan yspan (fun i hi=>nn ⟨i,hi⟩)
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ ex run hh halt).2
  rw [eq]
  obtain ⟨h0,_,_,_,_,hP,_,hQ,_,hFront⟩:=returned_values (initial:=a0) nd hc hp
  have layout:=coefficient_layout n (a.indices 31)
  have grow:=returned_growth (initial:=a0) nd hc hp
  have ptr:=returned_indices hc hp 120004 (by decide) (Or.inr (by decide)) (Or.inl (by decide))
  refine ⟨h0,@returned_reals n j a0 c k hc hp 106180 (by decide) (Or.inl (by decide)),?_,?_,?_,hFront,grow,@returned_indices n j a0 c k hc hp,?_⟩
  · change (returned k).indices 126150+2*(n+1)≤(returned k).indices 31
    rw [hP,hFront];exact layout.2.1
  · change (returned k).indices 126152+2*(n+1)≤(returned k).indices 31
    rw [hQ,hFront];exact layout.2.2.2
  · change (returned k).indices 120004+2*n≤(returned k).indices 31
    rw [ptr];exact live.trans grow
  · intro j hj;exact returned_memory hc hp j (Or.inl hj)
end NLARootRecurrentPhase
end
