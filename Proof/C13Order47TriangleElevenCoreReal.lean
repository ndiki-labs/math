module
import all C13Order47TriangleElevenCoreCheck
import all C13Order43ExteriorLedger
import all C13Order45TuranReturn

/-! Interpret the certificate using the induced graph on the actual
triangle and return. Every optional edge is mapped to its genuine code. -/
namespace Erdos556External.C13Order47TriangleElevenCoreCheck

open RamseyC12
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13SmallCliqueChordCap (pathSet present)
open C13CliqueNineShortBudget (cliqueSet)
open C13SmallCliqueMarkedBlocks (clique threshold)
open C13Order43MotifEmbedding (ModeOf embedding line)
open C12ShortCircumference (relation)
open C13Order47TriangleTwelveCoreCheck (V decode RuleTree Cover Live)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

private def pad {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 0)
    (z : Fin n) (fresh : z∈exterior T) : V ↪ Fin n where
  toFun i := if hi : i.val<15 then embedding v ⟨i.val,hi⟩ else z
  inj' := by
    intro i j eq
    by_cases iFit : i.val<15
    · by_cases jFit : j.val<15
      · simp only [dite_eq_left iFit,dite_eq_left jFit] at eq
        exact Fin.ext (congrArg (fun q : C13Order43MotifEmbedding.V 0=>q.val) ((embedding v).injective eq))
      simp only [dite_eq_left iFit,dite_eq_right jFit] at eq
      exact False.elim ((priorTuran% C13Order43MotifPaid Erdos556External.C13Order43MotifPaid.fresh)
        v fresh ⟨⟨i.val,iFit⟩,eq⟩)
    by_cases jFit : j.val<15
    · simp only [dite_eq_right iFit,dite_eq_left jFit] at eq
      exact False.elim ((priorTuran% C13Order43MotifPaid Erdos556External.C13Order43MotifPaid.fresh)
        v fresh ⟨⟨j.val,jFit⟩,eq.symm⟩)
    have a := i.isLt
    have b := j.isLt
    exact Fin.ext (by omega)

private theorem pad_actual {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 0)
    (z : Fin n) (fresh : z∈exterior T) (i : V) (hi : i.val<15) :
    pad v z fresh i=embedding v ⟨i.val,hi⟩ := by
  exact dite_eq_left hi

theorem basics {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 0)
    (z : Fin n) (fresh : z∈exterior T) :
    ∀ i,base i=true → Live G (pad v z fresh) i := by
  intro i baseEdge
  unfold base at baseEdge
  dsimp at baseEdge
  split at baseEdge
  · rename_i aFit
    split at baseEdge
    · rename_i bFit
      unfold Live
      rw [pad_actual v z fresh _ aFit,pad_actual v z fresh _ bFit]
      exact C13Order43MotifEmbedding.edges v baseEdge
    contradiction
  contradiction

theorem avoidsFour {n : Nat} {G : Graph n} {T : Triangular G} (tri : T.a=0) :
    ¬∃ f : Fin 4 ↪ Fin n,∀ i j,i≠j → G.adj (f i) (f j)=true := by
  have no := T.maximal
  rw [show clique T.a=3 by rw [tri];decide] at no
  exact no

private theorem decoded {i j : V} (order : i.val<j.val) :
    decode (16*i.val+j.val)=(i,j) := by
  unfold decode
  have a := i.isLt
  have b := j.isLt
  apply Prod.ext <;> apply Fin.ext
  · change (16*i.val+j.val)/16%16=i.val
    omega
  · change (16*i.val+j.val)%16=j.val
    omega

private theorem fromLine {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 0)
    (tri : T.a=0) {x y : Fin 15} (far : x.val+1<y.val) (inside : y.val≤11)
    (hit : (relation G).Adj (embedding v x) (embedding v y)) :
    let code := 8*x.val+(11-y.val)
    code∈present T ∧ x.val+(11-y.val)≤7 := by
  let code := 8*x.val+(11-y.val)
  let a : Fin (C13Order43MotifModel.len 0+1) := ⟨x.val,by change x.val<12;omega⟩
  let b : Fin (C13Order43MotifModel.len 0+1) := ⟨y.val,by change y.val<12;omega⟩
  have eqX : line (m:=0) a=x := Fin.ext rfl
  have eqY : line (m:=0) b=y := Fin.ext rfl
  change (relation G).Adj (C13Order43MotifEmbedding.put v x) (C13Order43MotifEmbedding.put v y) at hit
  rw [←eqX,←eqY,C13Order43MotifEmbedding.imagesLine v a,C13Order43MotifEmbedding.imagesLine v b] at hit
  let a' := finCongr (congrArg (·+1) v.length) a
  let b' := finCongr (congrArg (·+1) v.length) b
  have length : T.route.length=11 := v.length.symm
  have fits := C13SmallCliqueEarGeometry.chord T.route (i:=a') (j:=b') (by change a.val+1<b.val;exact far) hit
  change x.val+(T.route.length-y.val)≤threshold T.a-2 at fits
  rw [length,show threshold T.a=9 by rw [tri];decide] at fits
  have left : code/8=x.val := by dsimp [code];omega
  have right : code%8=11-y.val := by dsimp [code];omega
  have aEq : (earOld% C13SmallCliqueChordCap Erdos556External.C13SmallCliqueChordCap.left) T code=a' :=
    Fin.ext (by change (code/8)%(T.route.length+1)=x.val;rw [left,length,Nat.mod_eq_of_lt];omega)
  have bEq : (earOld% C13SmallCliqueChordCap Erdos556External.C13SmallCliqueChordCap.right) T code=b' :=
    Fin.ext (by change T.route.length-code%8=y.val;rw [right,length];omega)
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by change code<64;dsimp [code];omega),?_,?_⟩,fits⟩
  · exact decide_eq_true (by rw [left,right,show threshold T.a=9 by rw [tri];decide];exact fits)
  change (relation G).Adj
    (T.route.route.path.vertex ((earOld% C13SmallCliqueChordCap Erdos556External.C13SmallCliqueChordCap.left) T code))
    (T.route.route.path.vertex ((earOld% C13SmallCliqueChordCap Erdos556External.C13SmallCliqueChordCap.right) T code))
  rwa [aEq,bEq]

theorem actualChord {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 0)
    (z : Fin n) (fresh : z∈exterior T) (P : C13Order45MaxChord.Pick T) :
    Live G (pad v z fresh) (force P.code) := by
  let pair := C13Order45MaxChord.actual P
  have eqL := C13Order45MaxChord.actualLeft P
  have eqR := C13Order45MaxChord.actualRight P
  have eqR12 : pair.b.val=11-P.code%8 := eqR.trans (congrArg (·-P.code%8) v.length.symm)
  have lfit : P.code/8<12 := by
    have := pair.a.isLt
    change pair.a.val<T.route.length+1 at this
    have ln : T.route.length=11 := v.length.symm
    have cap : pair.a.val<12 := this.trans_le (by omega)
    omega
  have rfit : 11-P.code%8<12 := by omega
  let a : Fin (C13Order43MotifModel.len 0+1) := ⟨P.code/8,lfit⟩
  let b : Fin (C13Order43MotifModel.len 0+1) := ⟨11-P.code%8,rfit⟩
  have left : (decode (force P.code)).1.val=a.val := by
    change (16*(P.code/8)+(11-P.code%8))/16%16=P.code/8
    omega
  have right : (decode (force P.code)).2.val=b.val := by
    change (16*(P.code/8)+(11-P.code%8))%16=11-P.code%8
    omega
  have la : (decode (force P.code)).1.val<15 := left.trans_lt (lfit.trans (by decide : 12<15))
  have rb : (decode (force P.code)).2.val<15 := right.trans_lt (rfit.trans (by decide : 12<15))
  unfold Live
  rw [pad_actual v z fresh _ la,pad_actual v z fresh _ rb]
  let leftV : C13Order43MotifEmbedding.V 0 := ⟨(decode (force P.code)).1.val,la⟩
  let rightV : C13Order43MotifEmbedding.V 0 := ⟨(decode (force P.code)).2.val,rb⟩
  change (relation G).Adj (embedding v leftV) (embedding v rightV)
  have eqA : leftV=line (m:=0) a := Fin.ext left
  have eqB : rightV=line (m:=0) b := Fin.ext right
  rw [eqA,eqB]
  change (relation G).Adj (C13Order43MotifEmbedding.put v (line a)) (C13Order43MotifEmbedding.put v (line b))
  rw [C13Order43MotifEmbedding.imagesLine v a,C13Order43MotifEmbedding.imagesLine v b]
  have aEq : finCongr (congrArg (·+1) v.length) a=pair.a := Fin.ext eqL.symm
  have bEq : finCongr (congrArg (·+1) v.length) b=pair.b := Fin.ext eqR12.symm
  rw [aEq,bEq]
  exact pair.edge

private theorem consecutiveBase : ∀ x y : V,y.val≤11 → x.val+1=y.val → base (16*x.val+y.val)=true := by
  decide +kernel

private theorem triangleBase : ∀ x y : V,12≤x.val → y.val<15 → x.val<y.val → base (16*x.val+y.val)=true := by
  decide +kernel

theorem realCap {n : Nat} {G : Graph n} {T : Triangular G} (tri : T.a=0)
    (length : T.route.length=11) (avoid : ¬G.ContainsCycle 13) (c : Nat)
    (z : Fin n) (fresh : z∈exterior T)
    (forced : c<64 → Live G (pad (⟨length.symm,by rw [tri];decide⟩ : ModeOf T 0) z fresh) (force c))
    (bound : ∀ i∈present T,c<64 ∧ C13Order45MaxChord.skip i≤C13Order45MaxChord.skip c)
    {rules : RuleTree} {stock : List Nat} {tree : Cover} (check : Verified c rules stock tree) :
    G.edgeCountIn (pathSet T∪cliqueSet T.vertices).toList≤cap c := by
  classical
  let v : ModeOf T 0 := ⟨length.symm,by rw [tri];decide⟩
  let F : Fin 15 ↪ Fin n := embedding v
  let H := G.induced F F.injective
  let K := pathSet T∪cliqueSet T.vertices
  have image : Finset.univ.map F=K := by
    ext x
    have left : x∈Finset.univ.map F ↔ x∈Set.range F := by simp
    rw [left,show Set.range F=Set.range T.route.route.path.vertex∪Set.range T.vertices from
      C13Order43MotifEmbedding.range_embedding v]
    simp [K,pathSet,cliqueSet]
  have listEq : K.toList.Perm ((List.finRange 15).map F) := by
    rw [←image]
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
      ((List.nodup_finRange _).map F.injective)).mpr
    intro x
    simp
  have edgeEq : G.edgeCountIn K.toList=H.edgeCount := by
    have compare := G.edgeCountIn_induced F F.injective (List.finRange 15)
    rw [Graph.edgeCountIn_finRange] at compare
    exact (G.edgeCountIn_perm listEq).trans compare.symm
  let E := (RamseyC9.edgePairs 15).filter (fun ij=>H.adj ij.1 ij.2)
  let X := E.toFinset.image (fun ij=>16*ij.1.val+ij.2.val)
  let baseFilter (i : Nat) := decide ((decode i).1.val<(decode i).2.val) && base i
  let basePart := (List.range 256).toFinset.filter (fun i=>baseFilter i=true)
  let bonus : Finset Nat := if c<64 then {force c} else ∅
  let mandatory := basePart ∪ bonus
  let S := X \ mandatory
  have countX : X.card=H.edgeCount := by
    have once := ((blocksFact% RamseyC9.edgePairs_nodup) 15).filter (fun ij=>H.adj ij.1 ij.2)
    unfold X
    rw [Finset.card_image_of_injective _ (show Function.Injective (fun ij : Fin 15×Fin 15=>16*ij.1.val+ij.2.val) from by
      intro a b eq
      change 16*a.1.val+a.2.val=16*b.1.val+b.2.val at eq
      apply Prod.ext <;> apply Fin.ext
      · have aa := a.2.isLt
        have bb := b.2.isLt
        omega
      · have aa := a.2.isLt
        have bb := b.2.isLt
        omega),List.toFinset_card_of_nodup (show E.Nodup from once)]
    rfl
  have member {i : Nat} (hi : i∈X) : i<256 ∧ Live G (pad v z fresh) i ∧
      ∃ x y : Fin 15,x.val<y.val ∧ i=16*x.val+y.val ∧ (relation G).Adj (F x) (F y) := by
    obtain ⟨⟨x,y⟩,seen,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨pair,actual⟩ := List.mem_filter.mp (List.mem_toFinset.mp seen)
    have order := RamseyC9.edgePairs_lt_of_mem pair
    have h : (relation G).Adj (F x) (F y) := actual
    have a := x.isLt
    have b := y.isLt
    let x' : V := ⟨x.val,by omega⟩
    let y' : V := ⟨y.val,by omega⟩
    have decodedXY : decode (16*x.val+y.val)=(x',y') := decoded (i:=x') (j:=y') order
    refine ⟨by omega,?_,x,y,order,rfl,h⟩
    unfold Live
    rw [decodedXY,pad_actual v z fresh _ a,pad_actual v z fresh _ b]
    exact h
  have cover (i : Nat) (hi : i∈S) : i∈domain c := by
    obtain ⟨atX,notMand⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨fit,_,x,y,order,rfl,edge⟩ := member atX
    let x' : V := ⟨x.val,by have := x.isLt;omega⟩
    let y' : V := ⟨y.val,by have := y.isLt;omega⟩
    have decodedXY : decode (16*x.val+y.val)=(x',y') := decoded (i:=x') (j:=y') order
    have nb : base (16*x.val+y.val)=false := by
      apply Bool.eq_false_of_ne_true
      intro yes
      apply notMand
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr (List.mem_range.mpr fit),by
          unfold baseFilter
          rw [decodedXY,decide_eq_true order,yes]
          rfl⟩)
    have nf : ¬(c<64 ∧ 16*x.val+y.val=force c) := by
      rintro ⟨fitC,eq⟩
      exact notMand (Finset.mem_union_right basePart (by simp [bonus,fitC,eq]))
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr fit,?_⟩
    unfold candidate
    rw [decodedXY]
    dsimp [x',y']
    have opt : (x.val<12 ∧ 12≤y.val ∧ y.val<15) ∨
        (c<64 ∧ y.val≤11 ∧ x.val+1<y.val ∧ x.val+(11-y.val)≤7 ∧
          (8*x.val+(11-y.val))/8+(8*x.val+(11-y.val))%8≤c/8+c%8) := by
      by_cases sx : x.val<12
      · by_cases sy : y.val≤11
        · have away : x.val+1<y.val := by
            by_contra! near
            exact Bool.false_ne_true (nb.symm.trans (consecutiveBase x' y' sy (by change x.val+1=y.val;omega)))
          obtain ⟨seat,short⟩ := fromLine v tri away sy edge
          have h := bound _ seat
          exact .inr ⟨h.1,sy,away,short,h.2⟩
        exact .inl ⟨sx,by omega,y.isLt⟩
      exact (Bool.false_ne_true (nb.symm.trans (triangleBase x' y' (by change 12≤x.val;omega) y.isLt order))).elim
    have neg : (decide (c<64) && (16*x.val+y.val==force c))=false := by
      apply Bool.eq_false_of_ne_true
      intro h
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      exact nf ⟨of_decide_eq_true a,beq_iff_eq.mp b⟩
    rw [decide_eq_true order,nb,neg]
    exact Bool.or_eq_true_iff.mpr (opt.elim (fun h=>.inl (decide_eq_true h))
      (fun h=>.inr (decide_eq_true h)))
  have needed := paid (basics v z fresh) forced avoid (avoidsFour tri) S cover
    (fun i hi=>(member (Finset.mem_sdiff.mp hi).1).2.1) check
  have mandatorySize : mandatory.card≤(if c<64 then 17 else 16) := by
    have b : ((List.range 256).filter baseFilter).length=16 := by decide +kernel
    have baseCard : basePart.card=16 := by
      unfold basePart
      rw [←List.toFinset_filter]
      exact (List.toFinset_card_of_nodup ((List.nodup_range).filter baseFilter)).trans b
    have upper := Finset.card_union_le basePart bonus
    change mandatory.card≤basePart.card+bonus.card at upper
    rw [baseCard] at upper
    by_cases lt : c<64 <;> simpa [bonus,lt] using upper
  have sum := Finset.card_sdiff_add_card_inter X mandatory
  have part : (X∩mandatory).card≤mandatory.card := Finset.card_le_card Finset.inter_subset_right
  have enough : (if c<64 then 17 else 16)≤cap c := by unfold cap;split <;> split <;> omega
  unfold room at needed
  clear * - needed mandatorySize sum part enough edgeEq countX
  rw [edgeEq,←countX]
  change S.card+(X∩mandatory).card=X.card at sum
  omega

#print axioms realCap
end Erdos556External.C13Order47TriangleElevenCoreCheck
