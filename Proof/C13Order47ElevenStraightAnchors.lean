module
import all C13Order46AnchorsByEnds

/-! Along an eleven-edge return the two endpoint anchor sets are disjoint.
The incompatible side contacts, and a twelve-edge path through a large
endpoint set, leave at most eighteen edges from the return to the clique. -/
namespace Erdos556External.C13Order47ElevenStraightAnchors

open RamseyC12 C12CliqueExteriorPaths C13PathsOnDisjointSets C13CliqueRestrictedEar
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliqueMarkedBlocks (clique threshold)
open C13CliqueNineShortBudget (cliqueSet)
open C13SmallCliqueChordCap (pathSet)
open C13Order45AnchorProfile (Position vertex)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

private def append {n l : Nat} {G : Graph n} {a b : Fin n} {S : Set (Fin n)}
    (P : On (relation G) l a b S) {y : Fin n} (fresh : y∉S)
    (edge : (relation G).Adj b y) : On (relation G) (l+1) a y (S∪{y}) := by
  let Y : On (relation G) 0 y y {y} :=
    ⟨RamseyC9.Graph.SimplePath.single (relation G) y,by intro i;fin_cases i;rfl⟩
  exact connect P Y (Set.disjoint_singleton_right.mpr fresh) edge

private theorem disjointEnds {n : Nat} {G : Graph n} (T : Triangular G)
    (eleven : T.route.length=11) (avoid : ¬G.ContainsCycle 13) :
    Disjoint (attachments G T.vertices T.route.route.x) (attachments G T.vertices T.route.route.y) := by
  apply Finset.disjoint_left.mpr
  intro a first last
  let P : On (relation G) T.route.length T.route.route.x T.route.route.y
      (Set.range T.route.route.path.vertex) := ⟨T.route.route.path,fun i=>⟨i,rfl⟩⟩
  have fresh : T.vertices a∉Set.range T.route.route.path.vertex := by
    rintro ⟨i,eq⟩
    exact T.route.route.exterior i ⟨a,eq.symm⟩
  let Q := append P fresh (attached last)
  exact avoid (by simpa only [eleven] using closes G Q ((relation G).symmetric (attached first)))

private theorem bigEndpoint {n : Nat} {G : Graph n} (T : Triangular G) (four : T.a=1)
    (avoid : ¬G.ContainsCycle 13) {s x y : Fin n} {S : Set (Fin n)}
    (P : On (relation G) 7 x y S) (outside : Disjoint S (Set.range T.vertices))
    (noStart : s∉S) (sOutside : s∉Set.range T.vertices)
    (large : 3≤(attachments G T.vertices s).card)
    (apart : Disjoint (attachments G T.vertices s) (attachments G T.vertices y))
    (positive : 0<(attachments G T.vertices y).card) :
    (attachments G T.vertices x).card≤1 := by
  classical
  obtain ⟨r,hr⟩ := Finset.card_pos.mp positive
  have rOut : r∉attachments G T.vertices s := fun h=>Finset.disjoint_left.mp apart h hr
  have leftSub : attachments G T.vertices s⊆Finset.univ.erase r :=
    fun j hj=>Finset.mem_erase.mpr ⟨fun eq=>rOut (eq ▸ hj),Finset.mem_univ _⟩
  have order : clique T.a=4 := by rw [four];decide
  have eraseSize : (Finset.univ.erase r).card=3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,order]
  have full := Finset.eq_of_subset_of_card_le leftSub (by omega)
  apply Finset.card_le_one.mpr
  suffices own : ∀ j∈attachments G T.vertices x,j=r by
    exact fun j hj k hk=>(own j hj).trans (own k hk).symm
  intro j hj
  by_contra jr
  have jLeft : j∈attachments G T.vertices s := by
    rw [full]
    exact Finset.mem_erase.mpr ⟨jr,Finset.mem_univ _⟩
  let R := (attachments G T.vertices s).erase j
  have residual : R.card≥2 := by rw [Finset.card_erase_of_mem jLeft];omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<R.card by omega)
  have vLeft := (Finset.mem_erase.mp hv).2
  have vj := (Finset.mem_erase.mp hv).1
  have vr : v≠r := fun h=>rOut (h ▸ vLeft)
  have spare : 0<(R.erase v).card := by rw [Finset.card_erase_of_mem hv];omega
  obtain ⟨u,hu⟩ := Finset.card_pos.mp spare
  have uv := (Finset.mem_erase.mp hu).1
  have uj := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
  have uLeft := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).2
  have ur : u≠r := fun h=>rOut (h ▸ uLeft)
  have out (a : Fin (clique T.a)) : T.vertices a∉S :=
    fun h=>Set.disjoint_left.mp outside h ⟨a,rfl⟩
  have distinct {a b : Fin (clique T.a)} (h : a≠b) : T.vertices a≠T.vertices b :=
    fun eq=>h (T.vertices.injective eq)
  let Q₁ := append P (out r) (attached hr)
  let Q₂ := append Q₁ (by simpa [out u] using distinct ur) (T.complete r u ur.symm)
  let Q₃ := append Q₂ (by simp [out v,distinct vr,distinct uv.symm]) (T.complete u v uv)
  have sLost (a : Fin (clique T.a)) : s≠T.vertices a := fun eq=>sOutside ⟨a,eq.symm⟩
  let Q₄ := append Q₃ (by simp [noStart,sLost]) ((relation G).symmetric (attached vLeft))
  have js : T.vertices j≠s := (sLost j).symm
  let Q₅ := append Q₄ (by simp [out j,distinct jr,distinct uj.symm,distinct vj.symm,js]) (attached jLeft)
  exact avoid (closes G Q₅ ((relation G).symmetric (attached hj)))

theorem paid {n : Nat} {G : Graph n} (T : Triangular G) (four : T.a=1)
    (eleven : T.route.length=11) (avoid : ¬G.ContainsCycle 13) :
    directed G (pathSet T) (cliqueSet T.vertices)≤18 := by
  classical
  let cast : Fin 12 ≃ Position T := finCongr (by rw [eleven])
  let D (i : Fin 12) := attachments G T.vertices (vertex T (cast i))
  let f (i : Fin 12) := (D i).card
  let P := T.route.route.path
  have left : vertex T (cast 0)=T.route.route.x := P.first
  have right : vertex T (cast 11)=T.route.route.y := by
    rw [show cast (11 : Fin 12)=Fin.last T.route.length from Fin.ext eleven.symm]
    exact P.last
  have dis : Disjoint (D 0) (D 11) := by
    change Disjoint (attachments G T.vertices (vertex T (cast 0))) (attachments G T.vertices (vertex T (cast 11)))
    rw [left,right]
    exact disjointEnds T eleven avoid
  have leftPos : 0<f 0 := by
    apply Finset.card_pos.mpr
    exact ⟨T.route.route.a,by
      change T.route.route.a∈attachments G T.vertices (vertex T (cast 0))
      rw [left]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,T.route.route.first⟩⟩
  have rightPos : 0<f 11 := by
    apply Finset.card_pos.mpr
    exact ⟨T.route.route.b,by
      change T.route.route.b∈attachments G T.vertices (vertex T (cast 11))
      rw [right]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,T.route.route.last⟩⟩
  have upper (i : Fin 12) : f i≤3 := by
    have bound := (priorTuran% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
      G T.vertices T.complete T.maximal (T.route.route.exterior (cast i))
    exact bound.trans_eq (show clique T.a-1=3 by rw [four];decide)
  have coincide {i j : Fin 12} (long : 8≤ j.val-i.val) (short : j.val-i.val<11)
      {a b : Fin (clique T.a)} (ha : a∈D i) (hb : b∈D j) : a=b := by
    have before : (cast i).val≤(cast j).val := by change i.val≤ j.val;omega
    let S := segment P (cast i) (cast j) before
    have fit (z : Fin ((cast j).val-(cast i).val+1)) : S.path.vertex z∈Set.range P.vertex := by
      obtain ⟨k,_,_,eq⟩ := S.contained z
      exact ⟨k,eq⟩
    exact C13Order45CommonAnchors.coincident T ⟨S.path,fit⟩ (attached ha) (attached hb)
      (by
        have e : threshold T.a=8 := by rw [four];decide
        change threshold T.a≤j.val-i.val
        rwa [e])
      (by change j.val-i.val<T.route.length; rwa [eleven])
  have fromLeft (i : Fin 12) (lo : 8≤ i.val) (hi : i.val<11) : f i≤1 := by
    obtain ⟨a,ha⟩ := Finset.card_pos.mp leftPos
    exact Finset.card_le_one.mpr (fun _ hb _ hc=>(coincide (i:=0) lo hi ha hb).symm.trans
      (coincide (i:=0) lo hi ha hc))
  have fromRight (i : Fin 12) (lo : 1≤ i.val) (hi : i.val≤3) : f i≤1 := by
    obtain ⟨a,ha⟩ := Finset.card_pos.mp rightPos
    exact Finset.card_le_one.mpr (fun _ hb _ hc=>(coincide (j:=11) (by omega) (by omega) hb ha).trans
      (coincide (j:=11) (by omega) (by omega) hc ha).symm)
  have absentRight (i : Fin 12) (lo : 8≤ i.val) (hi : i.val<11) (large : 2≤f 0) : f i=0 := by
    by_contra! pos
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero pos)
    have sparse : f 0≤1 := Finset.card_le_one.mpr
      (fun _ ha _ hc=>(coincide (i:=0) lo hi ha hb).trans (coincide (i:=0) lo hi hc hb).symm)
    omega
  have absentLeft (i : Fin 12) (lo : 1≤ i.val) (hi : i.val≤3) (large : 2≤f 11) : f i=0 := by
    by_contra! pos
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero pos)
    have sparse : f 11≤1 := Finset.card_le_one.mpr
      (fun _ hb _ hc=>(coincide (j:=11) (by omega) (by omega) ha hb).symm.trans
        (coincide (j:=11) (by omega) (by omega) ha hc))
    omega
  have incompatible {i j : Fin 12} (iLo : 1≤ i.val) (iHi : i.val≤3)
      (jLo : 8≤ j.val) (jHi : j.val<11) (long : 8≤ j.val-i.val) : f i+f j≤1 := by
    have a := fromRight i iLo iHi
    have b := fromLeft j jLo jHi
    by_contra! sum
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0<f i by omega)
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<f j by omega)
    obtain ⟨l,hl⟩ := Finset.card_pos.mp leftPos
    obtain ⟨r,hr⟩ := Finset.card_pos.mp rightPos
    have alpha := coincide (i:=0) jLo jHi hl hv
    have beta := coincide (j:=11) (by omega) (by omega) hu hr
    have bridge := coincide long (by omega) hu hv
    exact Finset.disjoint_left.mp dis hl ((alpha.trans (bridge.symm.trans beta)).symm ▸ hr)
  have restrict {i j s : Fin 12} (dist : (cast j).val-(cast i).val=7)
      (before : (cast i).val≤(cast j).val) (sFresh : (cast s).val<(cast i).val ∨ (cast j).val<(cast s).val)
      (endpoints : Disjoint (D s) (D j)) (positive : 0<f j) (large : 3≤f s) : f i≤1 := by
    let segmentOn := segment P (cast i) (cast j) before
    have apart : Disjoint (Interval P (cast i) (cast j)) (Set.range T.vertices) := by
      apply Set.disjoint_left.mpr
      rintro z ⟨k,_,_,eq⟩ h
      exact T.route.route.exterior k (eq.symm ▸ h)
    have fresh : P.vertex (cast s)∉Interval P (cast i) (cast j) := by
      rintro ⟨k,lo,hi,eq⟩
      have same := P.injective eq
      rw [same] at lo hi
      omega
    exact bigEndpoint T four avoid (dist ▸ segmentOn) apart fresh (T.route.route.exterior (cast s))
      large endpoints positive
  have middleLeft (large : 3≤f 0) : f 4≤1 :=
    restrict (i:=4) (j:=11) (s:=0) rfl (by change (4:Nat)≤11;decide) (.inl (by change (0:Nat)<4;decide)) dis rightPos large
  have middleRight (large : 3≤f 11) : f 7≤1 := by
    let S := segment P (cast 0) (cast 7) (by change (0:Nat)≤7;decide)
    let Re : On (relation G) 7 (P.vertex (cast 7)) (P.vertex (cast 0)) (Interval P (cast 0) (cast 7)) :=
      ⟨S.path.reverse,fun i=>S.contained i.rev⟩
    have apart : Disjoint (Interval P (cast 0) (cast 7)) (Set.range T.vertices) := by
      apply Set.disjoint_left.mpr
      rintro z ⟨k,_,_,eq⟩ h
      exact T.route.route.exterior k (eq.symm ▸ h)
    have fresh : P.vertex (cast 11)∉Interval P (cast 0) (cast 7) := by
      rintro ⟨k,lo,hi,eq⟩
      have same := P.injective eq
      rw [same] at hi
      exact (by decide : ¬(11:Nat)≤7) hi
    exact bigEndpoint T four avoid Re apart fresh (T.route.route.exterior (cast 11))
      large dis.symm leftPos
  have total : (∑ i : Fin 12,f i)≤18 := by
    have a0 := upper 0; have a1 := fromRight 1 (by decide) (by decide)
    have a2 := fromRight 2 (by decide) (by decide); have a3 := fromRight 3 (by decide) (by decide)
    have a4 := upper 4; have a5 := upper 5; have a6 := upper 6; have a7 := upper 7
    have a8 := fromLeft 8 (by decide) (by decide); have a9 := fromLeft 9 (by decide) (by decide)
    have a10 := fromLeft 10 (by decide) (by decide); have a11 := upper 11
    have listed : (Finset.univ : Finset (Fin 12))={0,1,2,3,4,5,6,7,8,9,10,11} := by decide
    rw [listed]
    simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton]
    change f 0+(f 1+(f 2+(f 3+(f 4+(f 5+(f 6+(f 7+(f 8+(f 9+(f 10+f 11))))))))))≤18
    by_cases bigL : 2≤f 0
    · have b8 := absentRight 8 (by decide) (by decide) bigL
      have b9 := absentRight 9 (by decide) (by decide) bigL
      have b10 := absentRight 10 (by decide) (by decide) bigL
      by_cases bigR : 2≤f 11
      · have b1 := absentLeft 1 (by decide) (by decide) bigR
        have b2 := absentLeft 2 (by decide) (by decide) bigR
        have b3 := absentLeft 3 (by decide) (by decide) bigR
        omega
      by_cases maxL : 3≤f 0
      · have b4 := middleLeft maxL
        omega
      omega
    by_cases bigR : 2≤f 11
    · have b1 := absentLeft 1 (by decide) (by decide) bigR
      have b2 := absentLeft 2 (by decide) (by decide) bigR
      have b3 := absentLeft 3 (by decide) (by decide) bigR
      by_cases maxR : 3≤f 11
      · have b7 := middleRight maxR
        omega
      omega
    have anti₁ := incompatible (i:=1) (j:=9) (by decide) (by decide) (by decide) (by decide) (by decide)
    have anti₂ := incompatible (i:=2) (j:=10) (by decide) (by decide) (by decide) (by decide) (by decide)
    omega
  let emb : Position T ↪ Fin n := ⟨vertex T,T.route.route.path.injective⟩
  rw [directed_rows,show pathSet T=Finset.univ.map emb from rfl,Finset.sum_map]
  have view : (∑ i : Position T,(row G (cliqueSet T.vertices) (emb i)).card)=
      ∑ i : Position T,(attachments G T.vertices (vertex T i)).card :=
    Finset.sum_congr rfl (fun i _=>
      (priorTuran% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.anchorCount) T (emb i))
  rw [view,←Equiv.sum_comp cast]
  exact total

#print axioms paid
end Erdos556External.C13Order47ElevenStraightAnchors
