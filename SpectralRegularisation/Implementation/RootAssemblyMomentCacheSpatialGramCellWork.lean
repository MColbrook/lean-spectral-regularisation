module

public import SpectralRegularisation.Implementation.RootAssemblyMomentPackPlanarGramWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentStoreSpatialResidentWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 21000
namespace NLARootBatch.MomentConstruction
open Matrix DeterministicSpectralRegularisation NLARootBatch.Packed NLABalancedRecoveryStageSequence NLARootBatch.TriangularPreparation NLANaturalIndexCode
open scoped Matrix.Norms.L2Operator

def cacheSpatialCell (side:Bool):=sequenceProgram (integerRectangle side) (sequenceProgram buildSpatialResident (storeGramRecord side))
def cacheCellClock (k b rows cols:ℕ):ℕ:=rows*(cols*(55+22*Nat.clog 2 k)+7)+11*rows+2*(cols*(15*rows+12))+9*b+240

theorem cache_spatial_gram_cell (side:Bool)(a:MachineState)(pc:a.pc=0){n d p rows cols floor:ℕ}(R:ℕ→ℕ→ℂ)
   (row:Fin rows→Fin (n-d))(col:Fin cols→Fin (n-d))
   (src:IntegerGramBank n d p R (a.indices (mantissaPort side)) a)
   (stride:a.indices 187462=n-d)(nr:a.indices 190481=rows)(nc:a.indices 190483=cols)
   (rl:a.indices 190480+rows≤a.indices 31)(cl:a.indices 190482+cols≤a.indices 31)(inv:a.indices 191000≤a.indices 31)
   (rowWords:∀i:Fin rows,a.memory (a.indices 190480+i.val)=((row i).val:ℝ))
   (colWords:∀j:Fin cols,a.memory (a.indices 190482+j.val)=((col j).val:ℝ))
   (n2:2≤n)(small:cols≤n)(bits:a.indices 187463=momentPackingBits n p)
   (shift:a.registers 187465=(groupMantissa (momentPackingBits n p):ℝ))(radix:a.registers 187466=((2^(26*momentPackingBits n p):ℕ):ℝ))
   (slot:recordOf side a+12≤floor)(earlier:floor≤a.indices 31):
    let b:=momentPackingBits n p
    ∃(t:ℕ)(f:MachineState)(M:Bool→ℕ→ℕ→ℝ)(cp bp:Bool→ℕ),
       execute (cacheSpatialCell side) t a=some f ∧ Halted (cacheSpatialCell side) f ∧ t≤cacheCellClock (n-d) b rows cols ∧
       SavedGramCell (recordOf side a) floor (f.indices 31) n b rows cols (a.indices 190480) (a.indices 190482)
         (a.indices 191000) cp bp M f.memory ∧
       (∀(i:Fin rows)(j:Fin cols),‖32*(⟨M false i j,M true i j⟩:ℂ)-
           ((tailMatrix d n R)ᴴ*tailMatrix d n R) (row i) (col j)‖≤2*((2:ℝ)^p)⁻¹) ∧
       f.indices 31=a.indices 31+2*(rows*cols)+2*(rows+cols) ∧ a.indices 191000≤f.indices 31 ∧
       (∀x,x<a.indices 31 → x<recordOf side a ∨ recordOf side a+12≤x → f.memory x=a.memory x) ∧
       (∀i,186000≤ i → i∉[187467,187469,187470,187471,190527,190528,190529] → f.indices i=a.indices i) ∧
       (∀i,186000≤ i → f.registers i=a.registers i):=by
  intro b
  obtain ⟨u,g,one,ho,uc,rect,start,gt,memory,index,reals⟩:=actual_planar_integer_gram side a pc n d p rows cols R row col src stride nr nc rl cl rowWords colWords
  let g0:MachineState:={g with pc:=0}
  have cert:PlanarIntegerGram n d p rows cols R row col g0:=⟨rect.dimensions,rect.span,rect.entries⟩
  have kept(i:ℕ)(hi:190000≤ i):g.indices i=a.indices i:=by
    apply index _ (by unfold rectIndex;omega)
    cases side <;>simp [rectArgs,destination,mantissaPort] <;>omega
  have gg:g0.indices 187463=b:=(index _ (by decide) (by cases side <;>decide)).trans bits
  obtain ⟨v,h,two,ht,vc,packed,fresh,sum,old,high,acc⟩:=pack_planar_gram g0 rfl cert n2 small gg
    ((reals _ (by decide)).trans shift) ((reals _ (by decide)).trans radix)
  let h0:MachineState:={h with pc:=0}
  have ready:ResidentR h0 n b rows cols (planarGramComponent g0 n p rows cols):=
    ⟨packed.count,packed.height,packed.bits,packed.mesh,packed.limit,packed.radix,packed.place,packed.positive,packed.small,
      packed.budget,packed.bounds,packed.cs,packed.bs,packed.data⟩
  have ix(i:ℕ)(hi:190000≤ i):h0.indices i=a.indices i:=(high i (by omega)).1.trans (kept i hi)
  have at0:recordOf side h0=recordOf side a:=by
    unfold recordOf;rw [ix _ (by cases side <;>decide),ix _ (by decide),ix _ (by decide),ix _ (by decide)]
  have gfront:a.indices 31≤g0.indices 31:=by change a.indices 31≤g.indices 31;rw [gt];omega
  have span:h0.indices 31=a.indices 31+2*(rows*cols)+2*(rows+cols):=sum.trans (congrArg (fun z=>z+_) gt)
  have hg:g0.indices 31≤h0.indices 31:=by change g0.indices 31≤h.indices 31;rw [sum];omega
  obtain ⟨f,three,hz,stored,outside,top,idx,reg⟩:=store_resident_gram side h0 rfl ready
    (by rw [at0];exact slot) (by rw [ix _ (by decide)];exact rl.trans (gfront.trans hg))
    (by rw [ix _ (by decide)];exact cl.trans (gfront.trans hg)) (fun part=>
      ⟨(earlier.trans gfront).trans (fresh part).1,(earlier.trans gfront).trans (fresh part).2⟩)
  rw [at0,ix 190480 (by decide),ix 190482 (by decide),ix 191000 (by decide)] at stored
  refine ⟨_,_,_,_,_,execute_sequence _ _ _ _ _ _ _ one ho (execute_sequence _ _ _ _ _ _ _ two ht three),
    halted_sequence _ _ _ (halted_sequence _ _ _ hz),?_,stored,acc,top.trans span,inv.trans ((gfront.trans hg).trans top.ge),?_,?_,?_⟩
  · change u+1+(v+1+78)≤_;unfold cacheCellClock
    change v≤11*rows+2*(cols*(15*rows+12))+9*b+147 at vc;omega
  · intro x low away
    apply (outside _ (at0 ▸ away)).trans
    exact (old _ (low.trans_le gfront)).trans (memory _ low)
  · intro i hi no
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at no
    apply (idx i (by omega) (by simp;omega)).trans
    apply (high i hi).1.trans
    apply index i (by unfold rectIndex;omega)
    cases side <;>simp [rectArgs,destination,mantissaPort] <;>omega
  · intro i hi;exact (reg i (by omega)).trans ((high i hi).2.trans (reals i (by unfold rectReal;omega)))
end NLARootBatch.MomentConstruction
end
