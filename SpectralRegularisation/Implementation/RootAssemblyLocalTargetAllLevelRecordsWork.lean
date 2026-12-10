module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetAdvanceLevelRecordsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction NLARootBatch.Packed
abbrev TargetRecordsAt {k:ℕ}(x:Fin k→ℂ)(z:ℂ)(T base done:ℕ)(f:MachineState):Prop:=
  ∀ h,h<done → ∀ j (hj:j<(listStencil 20).length),StoredCandidate x z T h
    (offsetCell 20 (sourceKey (cellWidth h) z) (listStencil 20)[j]) (base+4*(h*1681+j)) f.memory
def targetRecordScan:=Scan.code 190345 193227 targetRecordStep
theorem all_target_records {k T start frozen:ℕ}{x:Fin k→ℂ}{z:ℂ}(a:MachineState)(pc:a.pc=0)
    (ctx:TargetScanGeometry x z T start frozen a)(level:a.indices 190345=0)
    (radix:a.registers 190368=1)(count:a.indices 193227=T+1)(rad:∀ i,‖x i‖≤2):
    ∃ t f,execute targetRecordScan t a=some f ∧ Halted targetRecordScan f ∧
      t≤(T+1)*(1681*(27*Nat.clog 2 (k+1)+202)+16)+1 ∧ f.indices 190345=T+1 ∧ f.registers 190368=(2:ℝ)^(T+1) ∧
      f.indices 31=a.indices 31+4*((T+1)*1681) ∧ TargetScanGeometry x z T start frozen f ∧ TargetRecordsAt x z T (a.indices 31) (T+1) f ∧
      (∀ y,y<a.indices 31 → f.memory y=a.memory y) ∧
      (∀ q,recordStepIKept q → f.indices q=a.indices q) ∧ (∀ q,recordStepRKept q → f.registers q=a.registers q):=by
  let fee:=1681*(27*Nat.clog 2 (k+1)+202)+14
  let B:=a.indices 31
  let I:=fun (h:ℕ)(s:MachineState)=>s.registers 190368=(2:ℝ)^h ∧ s.indices 31=B+4*(h*1681) ∧
    TargetScanGeometry x z T start frozen s ∧ TargetRecordsAt x z T B h s ∧ (∀ y,y<B → s.memory y=a.memory y) ∧
    (∀ q,recordStepIKept q → s.indices q=a.indices q) ∧ ∀ q,recordStepRKept q → s.registers q=a.registers q
  have init:I 0 a:=⟨by simpa using radix,by simp [B],ctx,fun j hj=>by omega,fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl⟩
  have step(h:ℕ)(p:MachineState)(lt:h<T+1)(old:I h p)(pos:p.indices 190345=h)(lim:p.indices 193227=T+1):
      ∃ t f,execute targetRecordStep t {p with pc:=0}=some f ∧ Halted targetRecordStep f ∧
        t≤fee ∧ I (h+1) f ∧ f.indices 190345=h+1 ∧ f.indices 193227=T+1:=by
    let c:MachineState:={p with pc:=0}
    obtain ⟨rx,top,scene,data,frame,ix,re⟩:=old
    have gc:TargetScanGeometry x z T start frozen c:=scene.transport scene.present (fun _ _=>rfl) (fun _ _=>rfl) rfl
    obtain ⟨t,f,go,hf,cost,lev,two,front,new,rows,mem,fi,fr⟩:=
      a_target_record_step c rfl gc (show h≤T by omega) pos rx rad
    have size:f.indices 31=B+4*((h+1)*1681):=by rw [front,show c.indices 31=_ from top];ring
    have records:TargetRecordsAt x z T B (h+1) f:=by
      intro h' hp j hj
      by_cases eq:h'=h
      · subst h'
        have row:=rows j hj
        rw [show c.indices 31=_ from top] at row
        convert row using 1 <;> ring
      · have below:h'<h:=by omega
        apply (data h' below j hj).copy
        intro addr _ endRow
        have js:j<1681:=by have length:(listStencil 20).length=1681:=(list_stencil 20).2.2;omega
        exact mem addr (Or.inl (by change _<p.indices 31;rw [top];omega))
    refine ⟨t,f,go,hf,cost,⟨two,size,new,records,?_,fun q ok=>(fi q ok).trans (ix q ok),fun q ok=>(fr q ok).trans (re q ok)⟩,lev,
      (fi _ (by decide)).trans lim⟩
    intro y low;exact (mem y (Or.inl (by change _<p.indices 31;rw [top];omega))).trans (frame y low)
  obtain ⟨t,f,ex,hf,cost,result,done,_⟩:=scan_by_local_price 190345 193227 (T+1) targetRecordStep I (fun _=>fee) step a init level count
  have reset:{a with pc:=0}=a:=by rw [←pc]
  rw [reset] at ex
  have normalized:fee+2=1681*(27*Nat.clog 2 (k+1)+202)+16:=by dsimp [fee]
  have geom:TargetScanGeometry x z T start frozen {f with pc:=Scan.finish targetRecordStep}:=
    result.2.2.1.transport result.2.2.1.present (fun _ _=>rfl) (fun _ _=>rfl) rfl
  exact ⟨_,_,ex,hf,by simpa [normalized] using cost,done,result.1,result.2.1,geom,result.2.2.2.1,
    result.2.2.2.2.1,result.2.2.2.2.2.1,result.2.2.2.2.2.2⟩
end NLARootBatch.LocalTarget
end
