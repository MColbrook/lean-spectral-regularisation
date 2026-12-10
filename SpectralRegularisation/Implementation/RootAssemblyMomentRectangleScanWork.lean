module

public import SpectralRegularisation.Implementation.RootBatchPackedSignScanControlWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.Packed

/-- Run a guarded loop over the actual index words. The length and every body clock include the two return/guard instructions. -/
theorem scan_forward (x y n C:ℕ)(body:Program)(P:ℕ→MachineState→Prop)
    (next:∀ j s,j<n → P j s → s.indices x=j → s.indices y=n →
      ∃ t f,execute body t {s with pc:=0}=some f ∧ Halted body f ∧ t≤C ∧
        P (j+1) f ∧ f.indices x=j+1 ∧ f.indices y=n)
    (s:MachineState)(atZero:P 0 s)(index:s.indices x=0)(limit:s.indices y=n):
    ∃ t f,execute (Scan.code x y body) t {s with pc:=0}=some {f with pc:=Scan.finish body} ∧
      Halted (Scan.code x y body) {f with pc:=Scan.finish body} ∧ t≤n*(C+2)+1 ∧
      P n f ∧ f.indices x=n ∧ f.indices y=n:=by
  let I:=fun rem (a:MachineState)=>∃ j:ℕ,j+rem=n ∧ P j a ∧ a.indices x=j ∧ a.indices y=n
  have off(a:MachineState)(ia:I 0 a):¬a.indices x<a.indices y:=by
    obtain ⟨j,e,_,rank,dim⟩:=ia;omega
  have advance (rem:ℕ)(a:MachineState)(ia:I (rem+1) a):
      a.indices x<a.indices y ∧ ∃ t f,execute body t {a with pc:=0}=some f ∧ Halted body f ∧ t≤C ∧ I rem f:=by
    obtain ⟨j,hj,prior,rank,dim⟩:=ia
    obtain ⟨t,f,go,hh,cost,new,ix,lim⟩:=next j a (by omega) prior rank dim
    exact ⟨by omega,t,f,go,hh,cost,j+1,by omega,new,ix,lim⟩
  obtain ⟨t,f,ex,hh,cost,j,eq,prop,rk,lim⟩:=Scan.loop I off advance n s ⟨0,by omega,atZero,index,limit⟩
  have jn:j=n:=by omega
  exact ⟨t,f,ex,hh,cost,jn ▸ prop,jn ▸ rk,lim⟩
end NLARootBatch.MomentConstruction
end
