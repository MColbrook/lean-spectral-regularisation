module

/- Attributed higher-client port of MultipointAllocationResultWork; original guarded source
SHA256 21298b3c6422a3a322074a5a5332c095e1ac5ff87c9eb3c75e2388f9e13e7019. Actual polynomial
execution is retargeted to the proved quotient-FFT backend and fixed radix32 layout; all
runtime dimensions, input norms, source bounds and output/frame meanings are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialMultipointWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientMultipointAllocationResult
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAFFTClientPolynomialMultipointProgram
  NLAFFTClientPolynomialMultipointLayout NLAFFTClientPolynomialMultipointInvariant NLAFFTClientPolynomialMultipointPrefix
  NLAFFTClientPolynomialMultipointLoop NLAFFTClientPolynomialMultipointExecution NLAPolynomialProductTreeLayout
  NLAPolynomialProductTreeAlgebra NLAPolynomialRemainderTreeAlgebra

def outputBase (k m B : ℕ) : ℕ :=
  remainderBase (treeEnd B (67*k+4) (Nat.clog 2 m)) (2^Nat.clog 2 m) (Nat.clog 2 m)

def compactFront (k m B : ℕ) : ℕ :=
  workspace (treeEnd B (67*k+4) (Nat.clog 2 m)) (2^Nat.clog 2 m) (Nat.clog 2 m)

def arenaEnd (k N m B : ℕ) : ℕ := workspaceEnd k (compactFront k m B) N (2^Nat.clog 2 m)

theorem multipointProgram_allocated (k N m psrc source B : ℕ) (hk : 32 ≤ k)
    (p : Polynomial ℂ) (points : ℕ → ℂ) (hp : p.degree < (N : WithBot ℕ))
    (hPBefore : psrc+2*N ≤ B) (hBefore : source+2*m ≤ B)
    (s : MachineState) (hpc : s.pc=0) (hN : s.indices 0=N) (hM : s.indices 1=m)
    (hP : s.indices 15=psrc) (hSource : s.indices 16=source) (hB : s.indices 17=B)
    (hPWords : ∀ i<N,readComplex s.memory psrc i=p.coeff i)
    (hWords : ∀ i<m,readComplex s.memory source i=points i) :
    ∃ steps f,execute (rootProgram k) steps s=some f ∧ Halted (rootProgram k) f ∧
      f.pc=address k 12 ∧ steps ≤ multipointClock k N m ∧
      f.indices 2605=2^Nat.clog 2 m ∧ f.indices 2616=compactFront k m B ∧
      f.indices 2636=outputBase k m B ∧
      B ≤ outputBase k m B ∧ outputBase k m B+2*m ≤ compactFront k m B ∧
      compactFront k m B ≤ arenaEnd k N m B ∧
      (∀ i<m,readComplex f.memory (f.indices 2636) i=p.eval (points i)) ∧
      (∀ x : ℕ,x<B ∨ arenaEnd k N m B ≤ x → f.memory x=s.memory x) ∧
      (∀ i : ℕ,2700 ≤ i → f.indices i=s.indices i) ∧
      (∀ r : ℕ,32 ≤ r → f.registers r=s.registers r) := by
  obtain ⟨tp,u,he0,hpu,ht0,hCapacity,hReady⟩:=
    prefix_execution k N m psrc source B hk p points hp hPBefore hBefore s hpc hN hM hP hSource hB hPWords hWords
  obtain ⟨tl,f,he1,hh,hpf,ht1,hFinal⟩:=
    loop_execution s k N m (Nat.clog 2 m) B (Nat.clog 2 m) 0 p points hk (by omega) u hpu hReady
  have hSpan : outputBase k m B+2*m ≤ compactFront k m B := by
    unfold outputBase compactFront workspace
    rw [remainderBase_succ]
    omega
  have hStart : B ≤ outputBase k m B := by
    unfold outputBase remainderBase treeEnd levelBase
    omega
  refine ⟨tp+tl,f,?_,hh,hpf,by unfold multipointClock;omega,hFinal.fixed.leaves,
    hFinal.fixed.workspace,hFinal.remainderCursor,hStart,hSpan,?_,?_,hFinal.memory,hFinal.indices,hFinal.registers⟩
  · rw [execute_add,he0,Option.bind_some];exact he1
  · unfold arenaEnd workspaceEnd;omega
  · intro i hi
    rw [hFinal.remainderCursor]
    have h:=hFinal.remainders i (hi.trans_le hCapacity) 0 (by simp [width_last])
    simpa [width_last,readComplex,Nat.mul_comm,nodeRemainder_leaf_value p m points i hi] using h

end NLAFFTClientMultipointAllocationResult
