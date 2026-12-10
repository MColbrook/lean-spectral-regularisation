module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetSideQueryContextWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction
def sideAllocationKept(side:Bool)(j:ℕ):Prop:=j∉[31,187500,187515,191410] ∧ j≠targetCoefficientsPort side ∧ j≠targetGramPort side ∧ (j<193101 ∨ 193111<j)
instance(side:Bool)(j:ℕ):Decidable (sideAllocationKept side j):=inferInstanceAs (Decidable (_∧_∧_∧_))
theorem allocate_original_side {n k r T M s start frozen atlas:ℕ}{side:Bool}{x:Fin k→ℂ}{U:Fin k→Fin r→ℂ}
    {cf:Fin n→Fin r→ℂ}{z:Fin n→ℂ}(a:MachineState)(pc:a.pc=0)
    (hier:QuerySource x T start frozen a)(source:AllTargetSource side x U cf z frozen a)
    (maxRank:max (a.indices 187430) (a.indices 187440)=M)(ord:a.indices 190379=s)
    (atlasPtr:a.indices (atlasBasePort side)=atlas)(stride:a.indices (atlasStridePort side)=(T+1)*k*(r*s)+k+1)
    (count:a.indices (if side then 192135 else 192132)=(T+1)*k*(r*s))
    (live:atlas+2*((T+1)*k*(r*s)+k+1)^2≤a.indices 31):
    let m:=queryWidth T M s
    let C:=a.indices 31
    let G:=targetCBase C m n
    ∃f,execute (allocateSideBanks side) 20 a=some f ∧ Halted (allocateSideBanks side) f ∧
      SideQueryContext side x U cf z T M s start frozen C G atlas f ∧ f.indices 31=targetGBase G m n ∧
      f.memory=a.memory ∧ f.registers=a.registers ∧ ∀j,sideAllocationKept side j → f.indices j=a.indices j:=by
  intro m C G
  obtain ⟨f,run,halt,w,size,maximum,co,gr,top,mem,re,ix⟩:=allocate_side_banks side a pc
  have width:localWidth (a.indices 190302) (a.indices 190379) (a.indices 187430) (a.indices 187440)=m:=by
    unfold localWidth;rw [hier.maxDepth,ord,maxRank];dsimp [m,queryWidth];ring
  rw [width] at w gr top
  rw [source.dim] at size gr top
  have fm(j:ℕ)(ok:sideAllocationKept side j):f.indices j=a.indices j:=ix j ok.1 ok.2.1 ok.2.2.1 ok.2.2.2
  have gpos:f.indices (targetGramPort side)=G:=by simpa only [G,C,targetCBase,coefficientWords] using gr
  have endPos:f.indices 31=targetGBase G m n:=by rw [top];dsimp [G,C,targetCBase,targetGBase,coefficientWords,gramWords];ring
  have span:a.indices 31≤f.indices 31:=by rw [top];omega
  have newHierarchy:=hier.move (f:=f) (hier.present.trans span) (fun y _=>congrFun mem y) (fun j need=>fm j (by
    simp [sourceGeometryPorts] at need;rcases need with h|h|h|h|h|h|h|h <;>subst j <;>cases side <;>decide))
  have newSource:=source.move (f:=f) (fun j need=>fm j (by
    cases side <;>simp [allSourcePorts,lowSlotBase] at need <;>rcases need with h|h|h|h|h|h <;>subst j <;>decide))
    (fun y _=>congrFun mem y)
  refine ⟨f,run,halt,⟨newHierarchy,newSource,hier.present,live,le_rfl,endPos.ge,size,
    (fm _ (by cases side <;>decide)).trans ord,maximum.trans maxRank,w,co,gpos,
    (fm _ (by cases side <;>decide)).trans atlasPtr,(fm _ (by cases side <;>decide)).trans stride,
    (fm _ (by cases side <;>decide)).trans count⟩,endPos,mem,re,fm⟩
end NLARootBatch.LocalTarget
end
