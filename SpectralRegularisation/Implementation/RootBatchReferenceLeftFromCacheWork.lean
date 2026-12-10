module

public import SpectralRegularisation.Implementation.RootBatchReferenceLeftFromFactorWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCachedScaleWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootIndividualReference NLABalancedRecoveryStageSequence

def scaledLeft := sequenceProgram cachedScale (sequenceProgram halfScale (situatedProgram true))

theorem left_from_cached_row {n : ℕ} (i:Fin n) (s:MachineState) (pc:s.pc=0)
    (dim:s.indices 178100=n) (label:s.indices 1=i.val)
    (w:ℝ) (wpos:0≤w) (square:s.memory (s.indices 114003+2*i.val)=w^2)
    (room:s.indices 120003+2*n*n≤s.indices 31) :
    let a:=(2:ℝ)^NLARootRealDyadicCount.ceiling w
    ∃ t f, execute scaledLeft t s=some f ∧ Halted scaledLeft f ∧
      t≤83*n+3*NLARootRealDyadicCount.ceiling w+82 ∧ f.indices 178120=s.indices 31+2*n ∧
      f.indices 178100=n ∧ f.indices 178101=s.indices 178101 ∧ f.indices 178103=s.indices 178103 ∧
      (∀ j : Fin n, NLAPolynomialDegree.readComplex f.memory (f.indices 178120) j.val=star (physicalW n s i j)/(a:ℂ)) ∧
      (∀ x, x<s.indices 31 → f.memory x=s.memory x) ∧
      f.registers 171226=s.registers 171226 ∧ f.registers 171227=s.registers 171227 := by
  intro a
  obtain ⟨v,ev,hv,scale,mem,ix,regs⟩:=cached_scale s pc w wpos (by rwa [label])
  let b:MachineState:={v with pc:=0}
  obtain ⟨eb,hb,scaled⟩:=half_scale b rfl
  let c:MachineState:={halved b with pc:=0}
  have ci (j:ℕ) (safe:j≠171241) : c.indices j=s.indices j:=ix j safe
  have cm : c.memory=s.memory:=mem
  have factor : 2*c.registers 129001=a:=scaled.trans scale
  have fa : 0<a := by dsimp [a];positivity
  have cp (j:ℕ) (lo:171225<j) (hi:j<171228) : c.registers j=s.registers j:=by
    change (halved b).registers j=_
    simp only [halved,Function.update_of_ne (by omega : j≠129001),Function.update_of_ne (by omega : j≠171240)]
    exact regs j (by omega) (by omega) (by omega)
  have cw : physicalW n c=physicalW n s:=by simp only [physicalW,cm,ci 120003 (by decide)]
  obtain ⟨u,f,eu,hu,cost,ptr,d0,d1,d2,words,memory,high⟩:=left_from_factor i c rfl
    ((ci _ (by decide)).trans dim) ((ci _ (by decide)).trans label) a fa factor
    (by rwa [ci 120003 (by decide),ci 31 (by decide)])
  have tail:=execute_sequence _ _ _ _ _ _ _ eb hb eu
  have done:=halted_sequence halfScale (situatedProgram true) _ hu
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ ev hv tail,halted_sequence _ _ _ done,by omega,
    ptr.trans (congrArg (fun z=>z+2*n) (ci 31 (by decide))),d0,
    d1.trans (ci _ (by decide)),d2.trans (ci _ (by decide)),?_,?_,
    (high _ (by decide)).trans (cp _ (by decide) (by decide)),(high _ (by decide)).trans (cp _ (by decide) (by decide))⟩
  · intro j
    change NLAPolynomialDegree.readComplex f.memory (f.indices 178120) j.val=_
    simpa only [cw] using words j
  · intro x hx
    exact (memory x (by rwa [ci 31 (by decide)])).trans (congrFun cm x)

end NLARootBatch.ReferenceTransport
end
