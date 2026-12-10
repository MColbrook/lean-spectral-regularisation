module

public import SpectralRegularisation.Implementation.RootBatchPenaltyPencilFrameWork
public import SpectralRegularisation.Implementation.RootBatchPencilPackPanelsWork

@[expose] public section

/-! Memory layout of the starter and pending records followed by all
five factor-packing work areas, in increasing address order. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLARootBatch.Log
  NLAFFTClientReferenceCauchyPencilCharpolyValues

structure Arena where
  N : ℕ
  H : ℕ
  B : ℕ
  T : ℕ
  K : ℕ
  L : ℕ
  V : ℕ
  R : ℕ
  sourceEnd : B+(2+2*N)+H*(2*(3*N+1))≤T
  scalarEnd : T+2*H≤K
  weightEnd : K+2*H*H≤L
  leftEnd : L+2*H*N≤V
  rightEnd : V+2*N*(H+1)≤R

def Arena.Ports (a : Arena) (s : MachineState) := n s=a.N ∧ h s=a.H ∧ base s=a.B ∧
  s.indices 131203=a.T ∧ s.indices 131204=a.K ∧ s.indices 131205=a.L ∧ s.indices 131206=a.V ∧ s.indices 131207=a.R

theorem Arena.t_le_k (a : Arena) : a.T≤a.K:=by have:=a.scalarEnd;omega
theorem Arena.k_le_l (a : Arena) : a.K≤a.L:=by have:=a.weightEnd;omega
theorem Arena.l_le_v (a : Arena) : a.L≤a.V:=by have:=a.leftEnd;omega
theorem Arena.v_le_r (a : Arena) : a.V≤a.R:=by have:=a.rightEnd;omega
theorem Arena.record_end (a : Arena) : recordBase a.N a.B a.H≤a.T:=by
  have e : (6*a.N+2)*a.H=a.H*(2*(3*a.N+1)):=by ring
  unfold recordBase;rw [e];have:=a.sourceEnd;omega

theorem Arena.ports_frame (a : Arena) {s f : MachineState} (ps : a.Ports s)
    (fr : ∀ i : ℕ, 131200 ≤ i → i ≤ 131207 → f.indices i=s.indices i) : a.Ports f:=by
  unfold Ports n h base at *
  rw [fr 131200 (by decide) (by decide),fr 131201 (by decide) (by decide),fr 131202 (by decide) (by decide),
    fr 131203 (by decide) (by decide),fr 131204 (by decide) (by decide),fr 131205 (by decide) (by decide),
    fr 131206 (by decide) (by decide),fr 131207 (by decide) (by decide)];exact ps

theorem Arena.panel_sep (a : Arena) {s : MachineState} (ps : a.Ports s) (part : Panel) :
    base s+offset part (n s)+h s*(2*(3*n s+1))≤addr part s:=by
  obtain ⟨pn,ph,pb,pt,pk,pl,pv,pr⟩:=ps
  cases part <;> simp only [offset,addr,dest,pn,ph,pb,pt,pl,pv]
  · have:=a.sourceEnd;omega
  · exact a.sourceEnd.trans (a.t_le_k.trans a.k_le_l)
  · have:=a.sourceEnd;have:=a.t_le_k;have:=a.k_le_l;have:=a.l_le_v;omega

theorem Arena.terms_frame (a : Arena) {s f : MachineState} (fr : ∀ x,x<a.T → f.memory x=s.memory x) (i : Fin a.H) :
    storedTerm a.N (recordBase a.N a.B i.val) f.memory=storedTerm a.N (recordBase a.N a.B i.val) s.memory:=
  old_record_frame f.memory s.memory fr a.record_end i.isLt

theorem matrix_frame {r c base bound : ℕ} (a b : ℕ→ℝ) (same : ∀ x,x<bound → a x=b x)
    (span : base+2*r*c≤bound) (i : Fin r) (j : Fin c) :
    NLAPolynomialDegree.readComplex a base (i.val*c+j.val)=NLAPolynomialDegree.readComplex b base (i.val*c+j.val):=
  read_before a b same (by simpa only [Nat.mul_assoc] using span) (⟨_,words_rect i j⟩ : Fin (r*c))
end NLARootBatch.Log.Pack
end
