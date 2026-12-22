module
public meta import Lean.PrivateName
import all C22Long7Cache3
import all C22Long7Cache4
import all C24Long7Cache3
import all C24Long7Cache6
import all C26Long7Cache4
import all C28Long7Cache12
import all C28Long7Cache9
import all C20LongNumeric
import all C28LongCover

namespace Erdos556External.TeamC20Long7
open C28LongRuleData C20LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

macro "C20Long7Cache9Imported%" moduleName:ident declaration:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore moduleName.getId.eraseMacroScopes
    declaration.getId.eraseMacroScopes))

private theorem qRoof : 7≤9 := by decide

private def r512 : Rule 7 := ⟨1,1981887568,6,7754802,2,7,[⟨(1,2),31763671056⟩,⟨(1,3),31710524496⟩,⟨(1,4),31763993136⟩,⟨(1,6),31810794576⟩,⟨(1,7),32231543856⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,6),31811777616⟩,⟨(2,7),32252445456⟩,⟨(3,4),31764001296⟩,⟨(3,7),32267133456⟩,⟨(4,7),32285008656⟩,⟨(6,7),32318435856⟩],[⟨[⟨(3,6),1985229328,3,6⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩],[]⟩]⟩
private theorem ready512 : r512.valid (C28ChordBounds.chord 10141282173668590862508378292266)=true :=
  C28LongCover.complete r512 (C28ChordBounds.chord 10141282173668590862508378292266) (by decide +kernel) (C28LongCover.check_sound r512 (by decide +kernel))
theorem value512 : Target.{u} 7 17 6 10141282173668590862508378292266 10141436918534747827009790673150 :=
  C20LongNumeric.leaf r512 (by decide) (by decide) (by decide) ready512 (by decide +kernel) (by decide +kernel)
private def r513 : Rule 7 := ⟨1,1985229328,6,7754785,1,7,[⟨(1,2),31763671056⟩,⟨(1,4),30707843376⟩,⟨(1,5),31712368656⟩,⟨(1,6),30656522256⟩,⟨(1,7),32231543856⟩,⟨(2,4),31763997456⟩,⟨(2,5),31717671696⟩,⟨(2,6),30742496016⟩,⟨(2,7),32252445456⟩,⟨(4,5),31767933456⟩,⟨(4,7),32285008656⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩]⟩
private theorem ready513 : r513.valid (C28ChordBounds.chord 10141282173668590863058134106122)=true :=
  C28LongCover.complete r513 (C28ChordBounds.chord 10141282173668590863058134106122) (by decide +kernel) (C28LongCover.check_sound r513 (by decide +kernel))
theorem value513 : Target.{u} 7 17 6 10141282173668590863058134106122 10141436918534747827559546487038 :=
  C20LongNumeric.leaf r513 (by decide) (by decide) (by decide) ready513 (by decide +kernel) (by decide +kernel)
private abbrev r514 : Rule 7 :=
  C20Long7Cache9Imported% C28Long7Cache12 Erdos556External.TeamC28Long7.r378
private theorem ready514 : r514.valid (C28ChordBounds.chord 10141282173668590862233501958154)=true :=
  C20Long7Cache9Imported% C28Long7Cache12 Erdos556External.TeamC28Long7.ready378
theorem value514 : Target.{u} 7 17 6 10141282173668590862233501958154 10141436916173528556915384910058 :=
  C20LongNumeric.leaf r514 (by decide) (by decide) (by decide) ready514 (by decide +kernel) (by decide +kernel)
private def r519 : Rule 7 := ⟨1,1985229328,5,484674,2,7,[⟨(2,4),31762711056⟩,⟨(2,5),31730270736⟩,⟨(2,6),30942855696⟩,⟨(2,7),32247202656⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814136336⟩,⟨(4,7),32285012496⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready519 : r519.valid (C28ChordBounds.chord 10141282173668653912628285145154)=true :=
  C28LongCover.complete r519 (C28ChordBounds.chord 10141282173668653912628285145154) (by decide +kernel) (C28LongCover.check_sound r519 (by decide +kernel))
theorem value519 : Target.{u} 7 17 6 10141282173668653912628285145290 10141436916173564585712403874026 :=
  C20LongNumeric.leaf r519 (by decide) (by decide) (by decide) ready519 (by decide +kernel) (by decide +kernel)
private abbrev r520 : Rule 7 :=
  C20Long7Cache9Imported% C26Long7Cache4 Erdos556External.TeamC26Long7.r334
private theorem ready520 : r520.valid (C28ChordBounds.chord 10141282173668590862233506152458)=true :=
  C20Long7Cache9Imported% C26Long7Cache4 Erdos556External.TeamC26Long7.ready334
theorem value520 : Target.{u} 7 17 6 10141282173668590862233506152458 10141436916173564585712408068330 :=
  C20LongNumeric.leaf r520 (by decide) (by decide) (by decide) ready520 (by decide +kernel) (by decide +kernel)
private abbrev r521 : Rule 7 :=
  C20Long7Cache9Imported% C24Long7Cache6 Erdos556External.TeamC24Long7.r356
private theorem ready521 : r521.valid (C28ChordBounds.chord 10141282173668590862370940911626)=true :=
  C20Long7Cache9Imported% C24Long7Cache6 Erdos556External.TeamC24Long7.ready356
theorem value521 : Target.{u} 7 17 6 10141282173668590862370940911626 10141436916173546571451337539818 :=
  C20LongNumeric.leaf r521 (by decide) (by decide) (by decide) ready521 (by decide +kernel) (by decide +kernel)
private abbrev r523 : Rule 7 :=
  C20Long7Cache9Imported% C28Long7Cache12 Erdos556External.TeamC28Long7.r384
private theorem ready523 : r523.valid (C28ChordBounds.chord 10141282173668590862233503006730)=true :=
  C20Long7Cache9Imported% C28Long7Cache12 Erdos556External.TeamC28Long7.ready384
theorem value523 : Target.{u} 7 17 6 10141282173668590862233503006730 10141436916173528557052829106346 :=
  C20LongNumeric.leaf r523 (by decide) (by decide) (by decide) ready523 (by decide +kernel) (by decide +kernel)
theorem value543 : Target.{u} 7 17 6 10141282173668590862233511395338 10141436918534738819947981177086 :=
  C20LongNumeric.leaf r523 (by decide) (by decide) (by decide) ready523 (by decide +kernel) (by decide +kernel)
private def r524 : Rule 7 := ⟨1,1985229328,5,410128,0,6,[⟨(0,1),31763669376⟩,⟨(0,2),31760593536⟩,⟨(0,4),31760462976⟩,⟨(0,6),30904964736⟩,⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(2,4),31760613936⟩,⟨(2,6),30942855696⟩,⟨(4,6),31814128176⟩],[⟨[⟨(1,6),1985221168,3,6⟩],[]⟩]⟩
private theorem ready524 : r524.valid (C28ChordBounds.chord 10141282173668626891030521970698)=true :=
  C28LongCover.complete r524 (C28ChordBounds.chord 10141282173668626891030521970698) (by decide +kernel) (C28LongCover.check_sound r524 (by decide +kernel))
theorem value524 : Target.{u} 7 17 6 10141282173668626891030521970698 10141436916173564585849848070314 :=
  C20LongNumeric.leaf r524 (by decide) (by decide) (by decide) ready524 (by decide +kernel) (by decide +kernel)
private abbrev r526 : Rule 7 :=
  C20Long7Cache9Imported% C24Long7Cache6 Erdos556External.TeamC24Long7.r360
private theorem ready526 : r526.valid (C28ChordBounds.chord 10141282176029774103668324565002)=true :=
  C20Long7Cache9Imported% C24Long7Cache6 Erdos556External.TeamC24Long7.ready360
theorem value526 : Target.{u} 7 17 6 10141282176029774103668324565002 10141436918534747827284670677226 :=
  C20LongNumeric.leaf r526 (by decide) (by decide) (by decide) ready526 (by decide +kernel) (by decide +kernel)
private abbrev r527 : Rule 7 :=
  C20Long7Cache9Imported% C28Long7Cache12 Erdos556External.TeamC28Long7.r383
private theorem ready527 : r527.valid (C28ChordBounds.chord 10141282173668590862233501958158)=true :=
  C20Long7Cache9Imported% C28Long7Cache12 Erdos556External.TeamC28Long7.ready383
theorem value527 : Target.{u} 7 17 6 10141282173668590862233501958158 10141436918534729812886161195246 :=
  C20LongNumeric.leaf r527 (by decide) (by decide) (by decide) ready527 (by decide +kernel) (by decide +kernel)
private def r529 : Rule 7 := ⟨1,1985229328,6,6636321,1,6,[⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(1,5),31767733056⟩,⟨(2,3),31763694096⟩,⟨(2,4),31760483376⟩,⟨(2,6),31811912976⟩,⟨(3,4),31764001296⟩,⟨(3,6),31812883776⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814128176⟩,⟨(5,6),31815119376⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,3),(2,5),2,508301509440⟩]⟩,⟨[⟨(1,6),1985028928,4,6⟩,⟨(3,5),1985229328,3,5⟩],[⟨(1,6),(3,5),2,508972733760⟩]⟩]⟩
private theorem ready529 : r529.valid (C28ChordBounds.chord 10141282173668590862233501958170)=true :=
  C28LongCover.complete r529 (C28ChordBounds.chord 10141282173668590862233501958170) (by decide +kernel) (C28LongCover.check_sound r529 (by decide +kernel))
theorem value529 : Target.{u} 7 17 6 10141282173668590862233501958170 10141436918534729812886161195262 :=
  C20LongNumeric.leaf r529 (by decide) (by decide) (by decide) ready529 (by decide +kernel) (by decide +kernel)
private def r530 : Rule 7 := ⟨1,1985229328,6,7754785,1,7,[⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(1,5),31767733056⟩,⟨(1,7),32231351616⟩,⟨(2,4),31728354576⟩,⟨(2,5),31730270736⟩,⟨(2,6),31811912976⟩,⟨(2,7),32247210816⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814128176⟩,⟨(4,7),32285012496⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(1,6),1985028928,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(1,6),(5,7),2,521142346560⟩]⟩]⟩
private theorem ready530 : r530.valid (C28ChordBounds.chord 10141282173668608876632011440154)=true :=
  C28LongCover.complete r530 (C28ChordBounds.chord 10141282173668608876632011440154) (by decide +kernel) (C28LongCover.check_sound r530 (by decide +kernel))
theorem value530 : Target.{u} 7 17 6 10141282173668608876632011440154 10141436918534747827284670677246 :=
  C20LongNumeric.leaf r530 (by decide) (by decide) (by decide) ready530 (by decide +kernel) (by decide +kernel)
private abbrev r531 : Rule 7 :=
  C20Long7Cache9Imported% C26Long7Cache4 Erdos556External.TeamC26Long7.r342
private theorem ready531 : r531.valid (C28ChordBounds.chord 10141282173668590862508379865098)=true :=
  C20Long7Cache9Imported% C26Long7Cache4 Erdos556External.TeamC26Long7.ready342
theorem value531 : Target.{u} 7 17 6 10141282173668590862508379865098 10141436916173564586124725977310 :=
  C20LongNumeric.leaf r531 (by decide) (by decide) (by decide) ready531 (by decide +kernel) (by decide +kernel)
theorem value564 : Target.{u} 7 17 6 10141282173668590862508388253706 10141436918534747827009800634590 :=
  C20LongNumeric.leaf r531 (by decide) (by decide) (by decide) ready531 (by decide +kernel) (by decide +kernel)
private def r532 : Rule 7 := ⟨1,1985229328,6,7750433,1,7,[⟨(1,2),31763671056⟩,⟨(1,3),31710524496⟩,⟨(1,4),31763993136⟩,⟨(1,6),31810794576⟩,⟨(1,7),32231543856⟩,⟨(2,3),31763694096⟩,⟨(2,4),31760483376⟩,⟨(2,6),31811912976⟩,⟨(3,4),31764001296⟩,⟨(3,7),32267133456⟩,⟨(4,6),31814128176⟩,⟨(4,7),32282666256⟩,⟨(6,7),32318435856⟩],[⟨[⟨(2,7),1982022928,5,7⟩,⟨(3,6),1985229328,3,6⟩],[⟨(2,7),(3,6),2,516043261200⟩]⟩]⟩
private theorem ready532 : r532.valid (C28ChordBounds.chord 10141282173668590862508379865130)=true :=
  C28LongCover.complete r532 (C28ChordBounds.chord 10141282173668590862508379865130) (by decide +kernel) (C28LongCover.check_sound r532 (by decide +kernel))
theorem value532 : Target.{u} 7 17 6 10141282173668590862508379865130 10141436916173564586124725977342 :=
  C20LongNumeric.leaf r532 (by decide) (by decide) (by decide) ready532 (by decide +kernel) (by decide +kernel)
theorem value570 : Target.{u} 7 17 6 10141282173668590862508388253738 10141436916173564586124733841662 :=
  C20LongNumeric.leaf r532 (by decide) (by decide) (by decide) ready532 (by decide +kernel) (by decide +kernel)
private def r533 : Rule 7 := ⟨1,1985229328,7,124076833,1,7,[⟨(1,2),31763671056⟩,⟨(1,3),31228835856⟩,⟨(1,4),31763993136⟩,⟨(1,5),31712368656⟩,⟨(1,6),31229219376⟩,⟨(1,7),32231543856⟩,⟨(2,3),31763694096⟩,⟨(2,4),31760483376⟩,⟨(2,6),31811912976⟩,⟨(3,4),31764001296⟩,⟨(3,5),31197585936⟩,⟨(3,6),31229227536⟩,⟨(3,7),32267133456⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814128176⟩,⟨(4,7),32282666256⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(2,5),1985229328,2,5⟩],[]⟩,⟨[⟨(2,7),1982022928,5,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready533 : r533.valid (C28ChordBounds.chord 10141282176029774103943202471946)=true :=
  C28LongCover.complete r533 (C28ChordBounds.chord 10141282176029774103943202471946) (by decide +kernel) (C28LongCover.check_sound r533 (by decide +kernel))
theorem value533 : Target.{u} 7 17 6 10141282176029774103943202471946 10141436918534747827559548584190 :=
  C20LongNumeric.leaf r533 (by decide) (by decide) (by decide) ready533 (by decide +kernel) (by decide +kernel)
private abbrev r534 : Rule 7 :=
  C20Long7Cache9Imported% C28Long7Cache9 Erdos556External.TeamC28Long7.r329
private theorem ready534 : r534.valid (C28ChordBounds.chord 10141282173668590862233508249610)=true :=
  C20Long7Cache9Imported% C28Long7Cache9 Erdos556External.TeamC28Long7.ready329
theorem value534 : Target.{u} 7 17 6 10141282173668590862233508249610 10141436918534720805549470646494 :=
  C20LongNumeric.leaf r534 (by decide) (by decide) (by decide) ready534 (by decide +kernel) (by decide +kernel)
theorem value535 : Target.{u} 7 17 6 10141282173668590862233508249642 10141436918534720804999714832638 :=
  C20LongNumeric.leaf r534 (by decide) (by decide) (by decide) ready534 (by decide +kernel) (by decide +kernel)
theorem value537 : Target.{u} 7 17 6 10141282173668608876632017731594 10141436916173555578513157521626 :=
  C20LongNumeric.leaf r534 (by decide) (by decide) (by decide) ready534 (by decide +kernel) (by decide +kernel)
theorem value544 : Target.{u} 7 17 6 10141282173668599869432762990602 10141436916173564585712410165418 :=
  C20LongNumeric.leaf r534 (by decide) (by decide) (by decide) ready534 (by decide +kernel) (by decide +kernel)
private abbrev r536 : Rule 7 :=
  C20Long7Cache9Imported% C22Long7Cache3 Erdos556External.TeamC22Long7.r406
private theorem ready536 : r536.valid (C28ChordBounds.chord 10141282173668590862783264063530)=true :=
  C20Long7Cache9Imported% C22Long7Cache3 Erdos556External.TeamC22Long7.ready406
theorem value536 : Target.{u} 7 17 6 10141282173668590862783264063530 10141436918534720805549470646526 :=
  C20LongNumeric.leaf r536 (by decide) (by decide) (by decide) ready536 (by decide +kernel) (by decide +kernel)
private def r538 : Rule 7 := ⟨1,1985229328,6,6566416,0,6,[⟨(0,1),31763669376⟩,⟨(0,4),30370321536⟩,⟨(0,6),30370190976⟩,⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(1,6),31229219376⟩,⟨(2,3),31763694096⟩,⟨(2,4),30375433776⟩,⟨(2,6),30375564336⟩,⟨(3,4),31764001296⟩,⟨(3,6),31229227536⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩],[]⟩]⟩
private theorem ready538 : r538.valid (C28ChordBounds.chord 10141282176029792118066840338442)=true :=
  C28LongCover.complete r538 (C28ChordBounds.chord 10141282176029792118066840338442) (by decide +kernel) (C28LongCover.check_sound r538 (by decide +kernel))
theorem value538 : Target.{u} 7 17 6 10141282176029792118066840338442 10141436918534738819947980128474 :=
  C20LongNumeric.leaf r538 (by decide) (by decide) (by decide) ready538 (by decide +kernel) (by decide +kernel)
private def r540 : Rule 7 := ⟨1,1985229328,5,414753,1,6,[⟨(1,2),31763671056⟩,⟨(1,4),30471971616⟩,⟨(1,5),31730270496⟩,⟨(1,6),30474060576⟩,⟨(2,4),30375433776⟩,⟨(2,5),31730270736⟩,⟨(2,6),30375564336⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(4,6),1985229328,4,6⟩],[]⟩]⟩
private theorem ready540 : r540.valid (C28ChordBounds.chord 10141282173668608876632017731598)=true :=
  C28LongCover.complete r540 (C28ChordBounds.chord 10141282173668608876632017731598) (by decide +kernel) (C28LongCover.check_sound r540 (by decide +kernel))
theorem value540 : Target.{u} 7 17 6 10141282173668608876632017731598 10141436918534738819947980128510 :=
  C20LongNumeric.leaf r540 (by decide) (by decide) (by decide) ready540 (by decide +kernel) (by decide +kernel)
private abbrev r541 : Rule 7 :=
  C20Long7Cache9Imported% C22Long7Cache3 Erdos556External.TeamC22Long7.r407
private theorem ready541 : r541.valid (C28ChordBounds.chord 10141282173668590862233509298186)=true :=
  C20Long7Cache9Imported% C22Long7Cache3 Erdos556External.TeamC22Long7.ready407
theorem value541 : Target.{u} 7 17 6 10141282173668590862233509298186 10141436918534738819947979079930 :=
  C20LongNumeric.leaf r541 (by decide) (by decide) (by decide) ready541 (by decide +kernel) (by decide +kernel)
private def r542 : Rule 7 := ⟨1,1985229328,5,414497,1,6,[⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,5),31767741216⟩,⟨(1,6),30474060576⟩,⟨(2,3),31763694096⟩,⟨(2,5),31767802896⟩,⟨(2,6),30405984816⟩,⟨(3,5),31767871776⟩,⟨(3,6),30405985056⟩,⟨(5,6),31815119376⟩],[]⟩
private theorem ready542 : r542.valid (C28ChordBounds.chord 10141282173668590862233509298190)=true :=
  C28LongCover.complete r542 (C28ChordBounds.chord 10141282173668590862233509298190) (by decide +kernel) (C28LongCover.check_sound r542 (by decide +kernel))
theorem value542 : Target.{u} 7 17 6 10141282173668590862233509298190 10141436918534738819947979079934 :=
  C20LongNumeric.leaf r542 (by decide) (by decide) (by decide) ready542 (by decide +kernel) (by decide +kernel)
theorem value578 : Target.{u} 7 17 6 10141282174849182482950920601614 10141282177210419768405909569790 :=
  C20LongNumeric.leaf r542 (by decide) (by decide) (by decide) ready542 (by decide +kernel) (by decide +kernel)
private def r545 : Rule 7 := ⟨1,1985229328,5,410400,0,6,[⟨(0,4),31760462976⟩,⟨(0,6),30370190976⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(2,6),31811912976⟩,⟨(3,4),31764001296⟩,⟨(4,6),31814136336⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(3,6),1985229328,3,6⟩],[⟨(0,2),(3,6),2,509276918400⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩]⟩
private theorem ready545 : r545.valid (C28ChordBounds.chord 10141282173668599869432765087746)=true :=
  C28LongCover.complete r545 (C28ChordBounds.chord 10141282173668599869432765087746) (by decide +kernel) (C28LongCover.check_sound r545 (by decide +kernel))
theorem value545 : Target.{u} 7 17 6 10141282173668599869432765087754 10141436916173564585712412262570 :=
  C20LongNumeric.leaf r545 (by decide) (by decide) (by decide) ready545 (by decide +kernel) (by decide +kernel)
private def r546 : Rule 7 := ⟨1,1898136928,6,5517840,0,5,[⟨(0,6),30370190976⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(2,6),30375564336⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814136336⟩,⟨(5,6),31815119376⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(2,5),1985229328,2,5⟩],[⟨(0,3),(2,5),1,30376543104⟩]⟩,⟨[⟨(0,4),1898136928,0,3⟩,⟨(3,5),1985229328,3,5⟩],[⟨(0,4),(3,5),1,30370518144⟩]⟩,⟨[⟨(0,5),1898136928,0,2⟩,⟨(3,6),1985229328,3,6⟩],[⟨(0,5),(3,6),1,30370522496⟩]⟩]⟩
private theorem ready546 : r546.valid (C28ChordBounds.chord 10141282173668599869432762990666)=true :=
  C28LongCover.complete r546 (C28ChordBounds.chord 10141282173668599869432762990666) (by decide +kernel) (C28LongCover.check_sound r546 (by decide +kernel))
theorem value546 : Target.{u} 7 17 6 10141282173668599869432762990666 10141436916173564585712412262634 :=
  C20LongNumeric.leaf r546 (by decide) (by decide) (by decide) ready546 (by decide +kernel) (by decide +kernel)
private def r548 : Rule 7 := ⟨1,1985229328,5,410401,1,6,[⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31762710816⟩,⟨(1,6),30474060576⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(2,6),30375564336⟩,⟨(3,4),31764001296⟩,⟨(4,6),31814136336⟩],[⟨[⟨(3,6),1985229328,3,6⟩],[]⟩]⟩
private theorem ready548 : r548.valid (C28ChordBounds.chord 10141282173668599869432762990606)=true :=
  C28LongCover.complete r548 (C28ChordBounds.chord 10141282173668599869432762990606) (by decide +kernel) (C28LongCover.check_sound r548 (by decide +kernel))
theorem value548 : Target.{u} 7 17 6 10141282173668599869432762990606 10141436916173564585712412262638 :=
  C20LongNumeric.leaf r548 (by decide) (by decide) (by decide) ready548 (by decide +kernel) (by decide +kernel)
private def r550 : Rule 7 := ⟨1,1985221168,5,414770,2,6,[⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(2,4),31762711056⟩,⟨(2,5),31767802896⟩,⟨(2,6),31811916816⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814136336⟩,⟨(5,6),31815119376⟩],[⟨[⟨(1,5),1985221168,3,5⟩,⟨(1,6),1985221168,3,6⟩],[⟨(1,5),(1,6),1,31827973168⟩]⟩]⟩
private theorem ready550 : r550.valid (C28ChordBounds.chord 10141282173668599869432755650570)=true :=
  C28LongCover.complete r550 (C28ChordBounds.chord 10141282173668599869432755650570) (by decide +kernel) (C28LongCover.check_sound r550 (by decide +kernel))
theorem value550 : Target.{u} 7 17 6 10141282173668599869432764039178 10141282176029837154612873527534 :=
  C20LongNumeric.leaf r550 (by decide) (by decide) (by decide) ready550 (by decide +kernel) (by decide +kernel)
private def r551 : Rule 7 := ⟨1,1985229328,6,6566416,0,6,[⟨(0,1),31763669376⟩,⟨(0,2),31762682496⟩,⟨(0,3),31763538816⟩,⟨(0,4),31762551936⟩,⟨(0,6),30370190976⟩,⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(2,6),31516144656⟩,⟨(3,4),31764001296⟩,⟨(4,6),31516275216⟩],[⟨[⟨(1,3),1985229328,1,3⟩],[]⟩,⟨[⟨(1,6),1985221168,3,6⟩,⟨(3,6),1985229328,3,6⟩],[⟨(1,6),(3,6),1,31477819408⟩]⟩]⟩
private theorem ready551 : r551.valid (C28ChordBounds.chord 10141436916173510541967126429706)=true :=
  C28LongCover.complete r551 (C28ChordBounds.chord 10141436916173510541967126429706) (by decide +kernel) (C28LongCover.check_sound r551 (by decide +kernel))
theorem value551 : Target.{u} 7 17 6 10141436916173510541967126429706 10141436918534747827147235918062 :=
  C20LongNumeric.leaf r551 (by decide) (by decide) (by decide) ready551 (by decide +kernel) (by decide +kernel)
private abbrev r553 : Rule 7 :=
  C20Long7Cache9Imported% C24Long7Cache3 Erdos556External.TeamC24Long7.r252
private theorem ready553 : r553.valid (C28ChordBounds.chord 10141282173668590862233512443914)=true :=
  C20Long7Cache9Imported% C24Long7Cache3 Erdos556External.TeamC24Long7.ready252
theorem value553 : Target.{u} 7 17 6 10141282173668590862233512443914 10141282176029837154063121907950 :=
  C20LongNumeric.leaf r553 (by decide) (by decide) (by decide) ready553 (by decide +kernel) (by decide +kernel)
private def r554 : Rule 7 := ⟨1,1985229328,5,414752,0,6,[⟨(0,2),30439387776⟩,⟨(0,4),31508804736⟩,⟨(0,5),31694472576⟩,⟨(0,6),31477339776⟩,⟨(2,4),30439408176⟩,⟨(2,5),31694804016⟩,⟨(2,6),31477368336⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩],[]⟩
private theorem ready554 : r554.valid (C28ChordBounds.chord 10141436916173501534767874834442)=true :=
  C28LongCover.complete r554 (C28ChordBounds.chord 10141436916173501534767874834442) (by decide +kernel) (C28LongCover.check_sound r554 (by decide +kernel))
theorem value554 : Target.{u} 7 17 6 10141436916173501534767874834442 10141436918534747826597484298478 :=
  C20LongNumeric.leaf r554 (by decide) (by decide) (by decide) ready554 (by decide +kernel) (by decide +kernel)
private def r555 : Rule 7 := ⟨1,1985229328,6,7754802,2,7,[⟨(2,3),31763694096⟩,⟨(2,4),30439408176⟩,⟨(2,5),31694804016⟩,⟨(2,6),30375564336⟩,⟨(2,7),32249239056⟩,⟨(3,4),31764001296⟩,⟨(3,5),31694488896⟩,⟨(3,6),30370456896⟩,⟨(3,7),32264774976⟩,⟨(4,5),31767933456⟩,⟨(4,7),32285004336⟩,⟨(5,6),31815119376⟩,⟨(5,7),32302506816⟩,⟨(6,7),32318435856⟩],[⟨[⟨(4,6),1985229328,4,6⟩],[]⟩]⟩
private theorem ready555 : r555.valid (C28ChordBounds.chord 10141282173668590862233512443930)=true :=
  C28LongCover.complete r555 (C28ChordBounds.chord 10141282173668590862233512443930) (by decide +kernel) (C28LongCover.check_sound r555 (by decide +kernel))
theorem value555 : Target.{u} 7 17 6 10141282173668590862233512443930 10141436918534747826597484298494 :=
  C20LongNumeric.leaf r555 (by decide) (by decide) (by decide) ready555 (by decide +kernel) (by decide +kernel)
private def r556 : Rule 7 := ⟨1,1985229328,7,106181136,0,6,[⟨(0,1),31763669376⟩,⟨(0,2),30439387776⟩,⟨(0,3),30625055616⟩,⟨(0,5),31694472576⟩,⟨(0,6),30370190976⟩,⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(1,6),30656522256⟩,⟨(2,3),31763694096⟩,⟨(2,4),30439408176⟩,⟨(2,5),31694804016⟩,⟨(2,6),30375564336⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(0,4),1914065968,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,4),(1,3),2,490584036480⟩]⟩,⟨[⟨(1,5),1916032528,1,3⟩,⟨(3,6),1985229328,3,6⟩],[⟨(1,5),(3,6),1,31829809168⟩]⟩,⟨[⟨(3,5),1985229328,3,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(3,5),(4,6),2,509294948880⟩]⟩]⟩
private theorem ready556 : r556.valid (C28ChordBounds.chord 10141282173668590862783268257802)=true :=
  C28LongCover.complete r556 (C28ChordBounds.chord 10141282173668590862783268257802) (by decide +kernel) (C28LongCover.check_sound r556 (by decide +kernel))
theorem value556 : Target.{u} 7 17 6 10141282173668590862783268257802 10141436918534747827147240112382 :=
  C20LongNumeric.leaf r556 (by decide) (by decide) (by decide) ready556 (by decide +kernel) (by decide +kernel)
private abbrev r557 : Rule 7 :=
  C20Long7Cache9Imported% C28Long7Cache9 Erdos556External.TeamC28Long7.r330
private theorem ready557 : r557.valid (C28ChordBounds.chord 10141282173668590862370947203082)=true :=
  C20Long7Cache9Imported% C28Long7Cache9 Erdos556External.TeamC28Long7.ready330
theorem value557 : Target.{u} 7 17 6 10141282173668590862370947203082 10141436918534729812886164865262 :=
  C20LongNumeric.leaf r557 (by decide) (by decide) (by decide) ready557 (by decide +kernel) (by decide +kernel)
private def r558 : Rule 7 := ⟨1,1985229328,6,6636321,1,6,[⟨(1,2),31763671056⟩,⟨(1,3),31761466176⟩,⟨(1,4),31761582096⟩,⟨(1,5),31767733056⟩,⟨(1,6),31810802736⟩,⟨(2,3),31763694096⟩,⟨(2,6),30375564336⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(4,6),30372430896⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,4),1985229328,2,4⟩,⟨(2,5),1985229328,2,5⟩,⟨(3,5),1985229328,3,5⟩],[⟨(2,4),(2,5),1,31768871984⟩,⟨(2,4),(3,5),2,508302754320⟩,⟨(2,5),(3,5),1,30375514944⟩]⟩]⟩
private theorem ready558 : r558.valid (C28ChordBounds.chord 10141282173668590862370947203098)=true :=
  C28LongCover.complete r558 (C28ChordBounds.chord 10141282173668590862370947203098) (by decide +kernel) (C28LongCover.check_sound r558 (by decide +kernel))
theorem value558 : Target.{u} 7 17 6 10141282173668590862370947203098 10141436918534729812886164865278 :=
  C20LongNumeric.leaf r558 (by decide) (by decide) (by decide) ready558 (by decide +kernel) (by decide +kernel)
private def r559 : Rule 7 := ⟨1,1985229328,6,6566416,0,6,[⟨(0,1),31763669376⟩,⟨(0,4),30372410496⟩,⟨(0,6),30372279936⟩,⟨(1,2),31763671056⟩,⟨(1,4),31761582096⟩,⟨(1,6),31810802736⟩,⟨(2,3),31763694096⟩,⟨(2,4),30375433776⟩,⟨(2,6),30375564336⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,6),30372430896⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩],[]⟩]⟩
private theorem ready559 : r559.valid (C28ChordBounds.chord 10141282173668608876769456685066)=true :=
  C28LongCover.complete r559 (C28ChordBounds.chord 10141282173668608876769456685066) (by decide +kernel) (C28LongCover.check_sound r559 (by decide +kernel))
theorem value559 : Target.{u} 7 17 6 10141282173668608876769456685066 10141436918534747827284674347262 :=
  C20LongNumeric.leaf r559 (by decide) (by decide) (by decide) ready559 (by decide +kernel) (by decide +kernel)
private abbrev r560 : Rule 7 :=
  C20Long7Cache9Imported% C22Long7Cache4 Erdos556External.TeamC22Long7.r412
private theorem ready560 : r560.valid (C28ChordBounds.chord 10141282173668590862370947727370)=true :=
  C20Long7Cache9Imported% C22Long7Cache4 Erdos556External.TeamC22Long7.ready412
theorem value560 : Target.{u} 7 17 6 10141282173668590862370947727370 10141436918534747827284674871550 :=
  C20LongNumeric.leaf r560 (by decide) (by decide) (by decide) ready560 (by decide +kernel) (by decide +kernel)
private def r561 : Rule 7 := ⟨1,1985229328,7,106181136,0,6,[⟨(0,1),31763669376⟩,⟨(0,2),30439387776⟩,⟨(0,3),31694603136⟩,⟨(0,4),30439257216⟩,⟨(0,5),31694472576⟩,⟨(0,6),30370190976⟩,⟨(1,2),31763671056⟩,⟨(1,4),31761582096⟩,⟨(1,6),31810802736⟩,⟨(2,3),31763694096⟩,⟨(2,4),30439408176⟩,⟨(2,5),31694804016⟩,⟨(2,6),30442411056⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(4,6),30442541616⟩,⟨(5,6),31815119376⟩],[⟨[⟨(1,3),1985229328,1,3⟩],[]⟩,⟨[⟨(1,5),1980912688,3,5⟩],[]⟩,⟨[⟨(3,5),1985229328,3,5⟩],[]⟩]⟩
private theorem ready561 : r561.valid (C28ChordBounds.chord 10141282173668590862370951397386)=true :=
  C28LongCover.complete r561 (C28ChordBounds.chord 10141282173668590862370951397386) (by decide +kernel) (C28LongCover.check_sound r561 (by decide +kernel))
theorem value561 : Target.{u} 7 17 6 10141282173668590862370951397386 10141436918534747827284679065854 :=
  C20LongNumeric.leaf r561 (by decide) (by decide) (by decide) ready561 (by decide +kernel) (by decide +kernel)
private def r562 : Rule 7 := ⟨1,1985229328,7,106181136,0,6,[⟨(0,1),31763669376⟩,⟨(0,3),30373397376⟩,⟨(0,6),30370190976⟩,⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(1,5),31712368656⟩,⟨(2,3),31763694096⟩,⟨(2,6),30375564336⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,4),1898337328,0,2⟩,⟨(1,6),1898337328,4,6⟩,⟨(2,5),1985229328,2,5⟩],[⟨(0,4),(1,6),1,31827571840⟩,⟨(0,4),(2,5),1,31768851584⟩,⟨(1,6),(2,5),2,508973110320⟩]⟩,⟨[⟨(0,5),1898337328,0,3⟩,⟨(3,6),1985229328,3,6⟩],[⟨(0,5),(3,6),2,485978490240⟩]⟩,⟨[⟨(2,4),1985229328,2,4⟩,⟨(3,5),1985229328,3,5⟩],[⟨(2,4),(3,5),2,508302754320⟩]⟩,⟨[⟨(4,6),1985229328,4,6⟩],[]⟩]⟩
private theorem ready562 : r562.valid (C28ChordBounds.chord 10141282173668590862508386156554)=true :=
  C28LongCover.complete r562 (C28ChordBounds.chord 10141282173668590862508386156554) (by decide +kernel) (C28LongCover.check_sound r562 (by decide +kernel))
theorem value562 : Target.{u} 7 17 6 10141282173668590862508386156554 10141436918534747827559554351322 :=
  C20LongNumeric.leaf r562 (by decide) (by decide) (by decide) ready562 (by decide +kernel) (by decide +kernel)
private def r563 : Rule 7 := ⟨1,1985229328,6,6636321,1,6,[⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31763993136⟩,⟨(1,5),31712368656⟩,⟨(1,6),30474060576⟩,⟨(2,3),31763694096⟩,⟨(2,6),30375564336⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,4),1985229328,2,4⟩,⟨(2,5),1985229328,2,5⟩,⟨(3,6),1985229328,3,6⟩],[⟨(2,4),(2,5),1,31768871984⟩,⟨(2,4),(3,6),2,486006942000⟩,⟨(2,5),(3,6),2,509276946960⟩]⟩,⟨[⟨(3,5),1985229328,3,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(3,5),(4,6),2,509294948880⟩]⟩]⟩
private theorem ready563 : r563.valid (C28ChordBounds.chord 10141282173668590862508386156558)=true :=
  C28LongCover.complete r563 (C28ChordBounds.chord 10141282173668590862508386156558) (by decide +kernel) (C28LongCover.check_sound r563 (by decide +kernel))
theorem value563 : Target.{u} 7 17 6 10141282173668590862508386156558 10141436918534747827559554351326 :=
  C20LongNumeric.leaf r563 (by decide) (by decide) (by decide) ready563 (by decide +kernel) (by decide +kernel)
private def r565 : Rule 7 := ⟨1,1985229328,6,6566416,0,6,[⟨(0,1),31763669376⟩,⟨(0,3),31710331776⟩,⟨(0,4),31760462976⟩,⟨(0,6),30421493376⟩,⟨(1,2),31763671056⟩,⟨(1,3),30707824656⟩,⟨(1,4),31763993136⟩,⟨(1,6),30656522256⟩,⟨(2,3),31763694096⟩,⟨(2,4),31760483376⟩,⟨(2,6),31811912976⟩,⟨(3,4),31764001296⟩,⟨(3,6),30710908176⟩,⟨(4,6),30656718096⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩]⟩
private theorem ready565 : r565.valid (C28ChordBounds.chord 10141282173668590863058144067594)=true :=
  C28LongCover.complete r565 (C28ChordBounds.chord 10141282173668590863058144067594) (by decide +kernel) (C28LongCover.check_sound r565 (by decide +kernel))
theorem value565 : Target.{u} 7 17 6 10141282173668590863058144067594 10141436918534747827559556448478 :=
  C20LongNumeric.leaf r565 (by decide) (by decide) (by decide) ready565 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC20Long7
