module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetEmptyRankBanksWork
public import SpectralRegularisation.Implementation.RootBatchEmbedTrueMomentSourceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentEmbed NLALocalIterationMixedMomentExecutionData
theorem rank_zero_physical_heads (a:MachineState)(pc:a.pc=0)(right:a.indices 187430=0)(left:a.indices 187440=0):
    let n:=a.indices 180000
    ∃t f,execute initializeLocalBanks t a=some f ∧ Halted initializeLocalBanks f ∧ t≤32*n+32 ∧
      f.indices 187500=1 ∧ f.indices 187515=n ∧ f.indices 31=a.indices 31+8*n ∧
      (∀side:Bool,a.indices (headPort side)+n≤a.indices 31 → ∀i:Fin n,headAndTail side 1 i.val f=a.memory (a.indices (headPort side)+i.val)) ∧
      (∀side:Bool,a.indices (headPort side)+n≤a.indices 31 → TailSpans side n 1 f) ∧
      (∀y,y<a.indices 31 → f.memory y=a.memory y) ∧
      (∀j,4≤j → j≠16 → j≠193246 → j∉[31,187500,187515,187530,187531,187532,187533,191410] →
        j<193101 ∨ 193111<j → f.indices j=a.indices j) ∧ ∀j,1≤j → f.registers j=a.registers j:=by
  intro n
  obtain ⟨u,f,go,hf,price,w,ord,_,cR,gR,cL,gL,top,zero,mem,ix,re⟩:=empty_rank_banks a pc right left
  have hp(side:Bool):f.indices (headPort side)=a.indices (headPort side):=ix _ (by cases side <;>decide) (by cases side <;>decide)
    (by cases side <;>decide) (by cases side <;>decide) (by cases side <;>decide)
  refine ⟨u,f,go,hf,price,w,ord,top,?_,?_,fun y old=>mem y (Or.inl old),ix,re⟩
  · intro side span i
    have live:a.indices (headPort side)+i.val<a.indices 31:=by have:=i.isLt;omega
    have z:NLAPolynomialDegree.readComplex f.memory (f.indices (187530+planeOffset side)) i.val=0:=zero _
        (by cases side <;>decide) _ i.isLt
    unfold headAndTail
    rw [hp,mem _ (Or.inl live)]
    simp [rowForm,Fin.sum_univ_succ,z]
  · intro side span
    have hl:f.indices (headPort side)+n≤f.indices 31:=by rw [hp,top];omega
    cases side
    · exact ⟨by change f.indices 187530+2*(n*1)≤f.indices 31;rw [cR,top];omega,
        by change f.indices 187531+2*(n*(1*1))≤f.indices 31;rw [gR,top];omega,hl⟩
    · exact ⟨by change f.indices 187532+2*(n*1)≤f.indices 31;rw [cL,top];omega,
        by change f.indices 187533+2*(n*(1*1))≤f.indices 31;rw [gL,top];omega,hl⟩
end NLARootBatch.LocalTarget
end
