module
import all Erdos556External.NucleusBadAnchorBound

/-! Private #556, Christian Hissibini. r85 BLOC1, both types≥3:
the actual two good anchors and four recruited witnesses close two real
clique paths into an odd cycle of exactly2m+1 vertices. The private
extension helper keeps the full support, needed for disjointness.
-/
namespace Erdos556External.NucleusTwoLargeClasses
open RamseyC9 ActualNucleusWitnessFrame NucleusBadAnchorBound NucleusWitnessTypes CompleteCutPaths
set_option autoImplicit false

private theorem extend_supported {N d : Nat} (G : Graph N) {a b : Fin N}
    (path : G.SimplePath d a b) (S : Fin N → Prop) (inside : ∀ i,S (path.vertex i))
    (v : Fin N) (outside : ¬S v) (edge : G.Adj b v) :
    ∃ full : G.SimplePath (d+1) a v,∀ i,full.vertex i=v ∨ S (full.vertex i) := by
  have fresh : ∀ i,path.vertex i≠v := fun i same => outside (same ▸ inside i)
  let full := path.snoc v fresh edge
  refine ⟨full,?_⟩
  intro i
  induction i using Fin.lastCases with
  | last => exact Or.inl full.last
  | cast i =>
    have same : full.vertex i.castSucc=path.vertex i := by
      change Fin.lastCases v path.vertex i.castSucc=path.vertex i
      exact Fin.lastCases_castSucc i
    exact Or.inr (same ▸ inside i)

private theorem through_clique {N m d : Nat} (G : Graph N) (positive : 0<d) (short : d<m)
    (R : Fin m → Fin N) (distinct : Function.Injective R)
    (clique : ∀ i j,i≠j → G.Adj (R i) (R j))
    (a b x y : Fin N) (ab : a≠b) (ax : a≠x) (ay : a≠y) (bx : b≠x) (byy : b≠y) (xy : x≠y)
    (away : ∀ i,a≠R i ∧ b≠R i ∧ x≠R i ∧ y≠R i)
    (p q : Fin m) (ends : p≠q) (first : G.Adj a x) (last : G.Adj b y)
    (xp : G.Adj x (R p)) (yq : G.Adj y (R q)) :
    ∃ path : G.SimplePath (d+4) a b,
      ∀ i,path.vertex i=a ∨ path.vertex i=b ∨ path.vertex i=x ∨ path.vertex i=y ∨ ∃ j,path.vertex i=R j := by
  obtain ⟨core,coreInside⟩ := G.clique_paths (length:=d) R distinct clique p q ends positive short
  let S0 := fun v => ∃ j,v=R j
  have xOutside : ¬S0 x := fun ⟨i,same⟩ => (away i).2.2.1 same
  obtain ⟨p1,s1⟩ := extend_supported G core.reverse S0 (fun i => coreInside i.rev) x xOutside (G.symmetric xp)
  let S1 := fun v => v=x ∨ S0 v
  have yOutside : ¬S1 y := by
    intro member
    rcases member with same | ⟨i,same⟩
    · exact xy same.symm
    · exact (away i).2.2.2 same
  obtain ⟨p2,s2⟩ := extend_supported G p1.reverse S1 (fun i => s1 i.rev) y yOutside (G.symmetric yq)
  let S2 := fun v => v=y ∨ S1 v
  have aOutside : ¬S2 a := by
    intro member
    rcases member with same | same | ⟨i,same⟩
    · exact ay same
    · exact ax same
    · exact (away i).1 same
  obtain ⟨p3,s3⟩ := extend_supported G p2.reverse S2 (fun i => s2 i.rev) a aOutside (G.symmetric first)
  let S3 := fun v => v=a ∨ S2 v
  have bOutside : ¬S3 b := by
    intro member
    rcases member with same | same | same | ⟨i,same⟩
    · exact ab same.symm
    · exact byy same
    · exact bx same
    · exact (away i).2.1 same
  obtain ⟨p4,s4⟩ := extend_supported G p3.reverse S3 (fun i => s3 i.rev) b bOutside (G.symmetric last)
  refine ⟨p4,?_⟩
  intro i
  rcases s4 i with atB | atA | atY | atX | within
  · exact Or.inr (Or.inl atB)
  · exact Or.inl atA
  · exact Or.inr (Or.inr (Or.inr (Or.inl atY)))
  · exact Or.inr (Or.inr (Or.inl atX))
  · exact Or.inr (Or.inr (Or.inr (Or.inr within)))

theorem cycle_from_two_good_anchors {N m : Nat} (five : 5≤m)
    {colour : Erdos556.EdgeColouring N} {red green blue : Fin 3}
    {sides : Bool → List (Fin N)} {side : Bool}
    (F : Data colour red green blue sides side m) (symmetric : ∀ x y,colour x y=colour y x)
    (a b : Fin N) (ha : a∈sides (!side)) (hb : b∈sides (!side)) (ab : a≠b)
    (aGood : ∀ bit,RedTwo F bit a) (bGood : ∀ bit,RedTwo F bit b) :
    Erdos556.MonochromaticCycle (2*m+1) colour := by
  have pair (bit) : ∃ x∈F.classList bit,∃ y∈F.classList bit,
      x≠y ∧ colour a x=F.cliqueColour ∧ colour b y=F.cliqueColour := by
    obtain ⟨x,hx,_,_,_,ax,_⟩ := aGood bit
    obtain ⟨y,hy,z,hz,yz,byy,bz⟩ := bGood bit
    by_cases same : x=y
    · exact ⟨x,hx,z,hz,(by rw [same];exact yz),ax,bz⟩
    · exact ⟨x,hx,y,hy,same,ax,byy⟩
  obtain ⟨x,hx,y,hy,xy,ax,byy⟩ := pair false
  obtain ⟨z,hz,t,ht,zt,az,bt⟩ := pair true
  have contacts (bit) (u v) (hu : u∈F.classList bit) (hv : v∈F.classList bit) :
      ∃ p q : Fin m,p≠q ∧ colour u (own F.P F.Q bit p)=F.cliqueColour ∧
        colour v (own F.P F.Q bit q)=F.cliqueColour := by
    obtain ⟨p,_,_,up,_⟩ := (F.type_at bit u hu).2.2.1
    obtain ⟨q,r,qr,vq,vr⟩ := (F.type_at bit v hv).2.2.1
    by_cases same : p=q
    · exact ⟨p,r,(by rw [same];exact qr),up,vr⟩
    · exact ⟨p,q,same,up,vq⟩
  obtain ⟨p0,p1,pEnds,xp,yp⟩ := contacts false x y hx hy
  obtain ⟨q0,q1,qEnds,zq,tq⟩ := contacts true z t hz ht
  let G := colourGraph colour symmetric F.cliqueColour
  have wIn (bit) (w) (hw : w∈F.classList bit) : w∈F.witnesses := F.witness_at bit w hw
  have anchorAway (c) (hc : c∈sides (!side)) (w) (hw : w∈F.witnesses) : c≠w := F.anchor_ne_witness c hc w hw
  have awayP (i) : a≠F.P i ∧ b≠F.P i ∧ x≠F.P i ∧ y≠F.P i :=
    ⟨fun same => F.anchor_outside_cut a ha (Or.inl ⟨i,same⟩),
      fun same => F.anchor_outside_cut b hb (Or.inl ⟨i,same⟩),
      fun same => F.witness_outside_cut x (wIn false x hx) (Or.inl ⟨i,same⟩),
      fun same => F.witness_outside_cut y (wIn false y hy) (Or.inl ⟨i,same⟩)⟩
  obtain ⟨left,leftInside⟩ := through_clique (d:=m-3) G (by omega) (by omega) F.P F.pDistinct
    (fun i j neq => ⟨fun same => neq (F.pDistinct same),F.pClique i j neq⟩)
    a b x y ab (anchorAway a ha x (wIn false x hx)) (anchorAway a ha y (wIn false y hy))
    (anchorAway b hb x (wIn false x hx)) (anchorAway b hb y (wIn false y hy)) xy awayP p0 p1 pEnds
    ⟨anchorAway a ha x (wIn false x hx),ax⟩ ⟨anchorAway b hb y (wIn false y hy),byy⟩
    ⟨(awayP p0).2.2.1,(by simpa [own] using xp)⟩ ⟨(awayP p1).2.2.2,(by simpa [own] using yp)⟩
  have awayQ (i) : b≠F.Q i ∧ a≠F.Q i ∧ t≠F.Q i ∧ z≠F.Q i :=
    ⟨fun same => F.anchor_outside_cut b hb (Or.inr ⟨i,same⟩),
      fun same => F.anchor_outside_cut a ha (Or.inr ⟨i,same⟩),
      fun same => F.witness_outside_cut t (wIn true t ht) (Or.inr ⟨i,same⟩),
      fun same => F.witness_outside_cut z (wIn true z hz) (Or.inr ⟨i,same⟩)⟩
  obtain ⟨right,rightInside⟩ := through_clique (d:=m-4) G (by omega) (by omega) F.Q F.qDistinct
    (fun i j neq => ⟨fun same => neq (F.qDistinct same),F.qClique i j neq⟩)
    b a t z (Ne.symm ab) (anchorAway b hb t (wIn true t ht)) (anchorAway b hb z (wIn true z hz))
    (anchorAway a ha t (wIn true t ht)) (anchorAway a ha z (wIn true z hz)) (Ne.symm zt) awayQ q1 q0 (Ne.symm qEnds)
    ⟨anchorAway b hb t (wIn true t ht),bt⟩ ⟨anchorAway a ha z (wIn true z hz),az⟩
    ⟨(awayQ q1).2.2.1,(by simpa [own] using tq)⟩ ⟨(awayQ q0).2.2.2,(by simpa [own] using zq)⟩
  have leftNotB (i) (before : i.val<m-3+4) : left.vertex i≠b := by
    intro same
    have values := congrArg Fin.val (left.injective (same.trans left.last.symm))
    change i.val=m-3+4 at values
    omega
  have rightNotA (i) (before : i.val<m-4+4) : right.vertex i≠a := by
    intro same
    have values := congrArg Fin.val (right.injective (same.trans right.last.symm))
    change i.val=m-4+4 at values
    omega
  have cross (u) (hu : u∈F.classList false) (v) (hv : v∈F.classList true) : u≠v :=
    NucleusTypedReserve.classes_disjoint F.witnesses F.labels u hu v hv
  have leftWitnessNotRight (w) (hw : w∈F.classList false) (j) : w≠right.vertex j := by
    intro same
    rcases rightInside j with atB | atA | atT | atZ | ⟨i,atQ⟩
    · exact anchorAway b hb w (wIn false w hw) (same.trans atB).symm
    · exact anchorAway a ha w (wIn false w hw) (same.trans atA).symm
    · exact cross w hw t ht (same.trans atT)
    · exact cross w hw z hz (same.trans atZ)
    · exact F.witness_outside_cut w (wIn false w hw) (Or.inr ⟨i,same.trans atQ⟩)
  have separate : ∀ i j,i.val<m-3+4 → j.val<m-4+4 → left.vertex i≠right.vertex j := by
    intro i j beforeI beforeJ same
    rcases leftInside i with atA | atB | atX | atY | ⟨p,atP⟩
    · exact rightNotA j beforeJ (same.symm.trans atA)
    · exact leftNotB i beforeI atB
    · exact leftWitnessNotRight x hx j (atX.symm.trans same)
    · exact leftWitnessNotRight y hy j (atY.symm.trans same)
    · rcases rightInside j with atB | atA | atT | atZ | ⟨q,atQ⟩
      · exact F.anchor_outside_cut b hb (Or.inl ⟨p,(atP.symm.trans (same.trans atB)).symm⟩)
      · exact F.anchor_outside_cut a ha (Or.inl ⟨p,(atP.symm.trans (same.trans atA)).symm⟩)
      · exact F.witness_outside_cut t (wIn true t ht) (Or.inl ⟨p,(atP.symm.trans (same.trans atT)).symm⟩)
      · exact F.witness_outside_cut z (wIn true z hz) (Or.inl ⟨p,(atP.symm.trans (same.trans atZ)).symm⟩)
      · exact F.apart p q (atP.symm.trans (same.trans atQ))
  have actual := G.cycle_of_two_paths left right (by omega) (by omega) separate
  have length : (m-3+4)+(m-4+4)=2*m+1 := by omega
  rw [length] at actual
  obtain ⟨vertices,distinct,edges⟩ := actual
  exact ⟨vertices,distinct,F.cliqueColour,fun i => (edges i).2⟩

theorem impossible_when_both_types_large {N m : Nat} (tail : 1499≤m)
    {colour : Erdos556.EdgeColouring N} {red green blue : Fin 3}
    {sides : Bool → List (Fin N)} {side : Bool}
    (F : Data colour red green blue sides side m) (symmetric : ∀ x y,colour x y=colour y x)
    (cycleFree : ¬Erdos556.MonochromaticCycle (2*m+1) colour)
    (largeSide : 23*m<10*(sides (!side)).length) (stocks : ∀ bit,3≤(F.classList bit).length) : False := by
  obtain ⟨anchors,distinct,inside,good⟩ := recruit_two_good_anchors F tail symmetric cycleFree largeSide stocks
  exact cycleFree (cycle_from_two_good_anchors (by omega) F symmetric (anchors 0) (anchors 1)
    (inside 0) (inside 1) (fun same => (by decide : (0 : Fin 2)≠1) (distinct same)) (good 0) (good 1))

#check impossible_when_both_types_large
end Erdos556External.NucleusTwoLargeClasses
