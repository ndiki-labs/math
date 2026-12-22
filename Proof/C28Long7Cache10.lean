module
import all C28LongNumeric
import all C28LongCover
import all C28Q7Pressure

namespace Erdos556External.TeamC28Long7
open C28LongRuleData C28LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

private def r340 : Rule 7 := ⟨1,1985229328,5,410401,1,6,[⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,4),31761582096⟩,⟨(1,6),30939637776⟩,⟨(2,3),31763694096⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(3,6),31010931216⟩,⟨(4,6),30945989136⟩],[⟨[⟨(2,4),1985229328,2,4⟩],[]⟩]⟩
private theorem ready340 : r340.valid (C28ChordBounds.chord 10141282173668626891236677255170)=true :=
  C28LongCover.complete r340 (C28ChordBounds.chord 10141282173668626891236677255170) (by decide +kernel) (C28LongCover.check_sound r340 (by decide +kernel))
theorem value340 : Target.{u} 7 10141282173668626891236677255170 10141436919715330440871548813542 :=
  C28LongNumeric.leaf r340 (by decide) (by decide) ready340 (by decide +kernel) (by decide +kernel)
private def r341 : Rule 7 := ⟨1,1985229328,5,410401,1,6,[⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,4),31762565136⟩,⟨(1,6),30908180496⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813091856⟩,⟨(4,6),31814136336⟩],[]⟩
private theorem ready341 : r341.valid (C28ChordBounds.chord 10141282173668635898298493042690)=true :=
  C28LongCover.complete r341 (C28ChordBounds.chord 10141282173668635898298493042690) (by decide +kernel) (C28LongCover.check_sound r341 (by decide +kernel))
theorem value341 : Target.{u} 7 10141282173668635898298493042690 10141436919715339448070803554534 :=
  C28LongNumeric.leaf r341 (by decide) (by decide) ready341 (by decide +kernel) (by decide +kernel)
private def r342 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(0,2),30942827136⟩,⟨(0,4),30905095296⟩,⟨(1,2),31763671056⟩,⟨(2,3),31763694096⟩,⟨(2,4),30912304656⟩,⟨(3,4),31764001296⟩],[⟨[⟨(0,3),1985229328,0,3⟩,⟨(1,4),1985229328,1,4⟩],[⟨(0,3),(1,4),2,508224938880⟩]⟩,⟨[⟨(1,3),1985229328,1,3⟩],[]⟩]⟩
private theorem ready342 : r342.valid (C28ChordBounds.chord 10141282173668626891030523019266)=true :=
  C28LongCover.complete r342 (C28ChordBounds.chord 10141282173668626891030523019266) (by decide +kernel) (C28LongCover.check_sound r342 (by decide +kernel))
theorem value342 : Target.{u} 7 10141282173668626891030523019266 10141436919715339448002088272098 :=
  C28LongNumeric.leaf r342 (by decide) (by decide) ready342 (by decide +kernel) (by decide +kernel)
private def r343 : Rule 7 := ⟨1,1985229328,5,274960,0,4,[⟨(0,1),31763669376⟩,⟨(0,2),30942827136⟩,⟨(0,4),30905095296⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(2,3),31763694096⟩,⟨(2,4),30912304656⟩,⟨(3,4),31764001296⟩],[⟨[⟨(0,3),1985229328,0,3⟩,⟨(1,4),1985229328,1,4⟩],[⟨(0,3),(1,4),2,508224938880⟩]⟩]⟩
private theorem ready343 : r343.valid (C28ChordBounds.chord 10141282173668626891030523019270)=true :=
  C28LongCover.complete r343 (C28ChordBounds.chord 10141282173668626891030523019270) (by decide +kernel) (C28LongCover.check_sound r343 (by decide +kernel))
theorem value343 : Target.{u} 7 10141282173668626891030523019270 10141436919715339448002088272102 :=
  C28LongNumeric.leaf r343 (by decide) (by decide) ready343 (by decide +kernel) (by decide +kernel)
private def r344 : Rule 7 := ⟨1,1985229328,6,5517840,0,5,[⟨(0,1),31763669376⟩,⟨(0,2),30942827136⟩,⟨(0,4),30905095296⟩,⟨(0,5),31694472576⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(2,3),31763694096⟩,⟨(2,4),30912304656⟩,⟨(2,5),30939829776⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(4,5),31767933456⟩],[⟨[⟨(0,3),1985229328,0,3⟩,⟨(1,4),1985229328,1,4⟩],[⟨(0,3),(1,4),2,508224938880⟩]⟩,⟨[⟨(1,5),1931761168,1,3⟩],[]⟩]⟩
private theorem ready344 : r344.valid (C28ChordBounds.chord 10141282173668626891099242496002)=true :=
  C28LongCover.complete r344 (C28ChordBounds.chord 10141282173668626891099242496002) (by decide +kernel) (C28LongCover.check_sound r344 (by decide +kernel))
theorem value344 : Target.{u} 7 10141282173668626891099242496002 10141436919715339448070807748838 :=
  C28LongNumeric.leaf r344 (by decide) (by decide) ready344 (by decide +kernel) (by decide +kernel)
private def r345 : Rule 7 := ⟨1,1985229328,5,414770,2,6,[⟨(2,3),31763694096⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,4),1985229328,2,4⟩,⟨(2,5),1985229328,2,5⟩,⟨(3,6),1985229328,3,6⟩],[⟨(2,4),(2,5),1,31768871984⟩,⟨(2,4),(3,6),2,496443359760⟩,⟨(2,5),(3,6),2,509276946960⟩]⟩,⟨[⟨(3,5),1985229328,3,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(3,5),(4,6),2,509294948880⟩]⟩]⟩
private theorem ready345 : r345.valid (C28ChordBounds.chord 10141282173668626891030518824970)=true :=
  C28LongCover.complete r345 (C28ChordBounds.chord 10141282173668626891030518824970) (by decide +kernel) (C28LongCover.check_sound r345 (by decide +kernel))
theorem value345 : Target.{u} 7 10141282173668626891030518824970 10141436919715339447864644075758 :=
  C28LongNumeric.leaf r345 (by decide) (by decide) ready345 (by decide +kernel) (by decide +kernel)
private def r346 : Rule 7 := ⟨1,1985229328,5,484674,2,7,[⟨(2,4),30912304656⟩,⟨(2,5),31694804016⟩,⟨(2,6),30942855696⟩,⟨(2,7),32249239056⟩,⟨(4,5),31767933456⟩,⟨(4,7),32285004336⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩]⟩
private theorem ready346 : r346.valid (C28ChordBounds.chord 10141282173668626891030523019274)=true :=
  C28LongCover.complete r346 (C28ChordBounds.chord 10141282173668626891030523019274) (by decide +kernel) (C28LongCover.check_sound r346 (by decide +kernel))
theorem value346 : Target.{u} 7 10141282173668626891030523019274 10141436919715339447864648270062 :=
  C28LongNumeric.leaf r346 (by decide) (by decide) ready346 (by decide +kernel) (by decide +kernel)
private def r347 : Rule 7 := ⟨1,1985229328,5,410401,1,6,[⟨(1,2),31763671056⟩,⟨(1,4),31761582096⟩,⟨(1,6),31810802736⟩,⟨(2,3),31763694096⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,6),30945989136⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,3),(2,4),2,508225009680⟩]⟩]⟩
private theorem ready347 : r347.valid (C28ChordBounds.chord 10141282173668626891167957778442)=true :=
  C28LongCover.complete r347 (C28ChordBounds.chord 10141282173668626891167957778442) (by decide +kernel) (C28LongCover.check_sound r347 (by decide +kernel))
theorem value347 : Target.{u} 7 10141282173668626891167957778442 10141436919715339448002087223534 :=
  C28LongNumeric.leaf r347 (by decide) (by decide) ready347 (by decide +kernel) (by decide +kernel)
private def r348 : Rule 7 := ⟨1,1985229328,6,6636321,1,6,[⟨(1,2),31763671056⟩,⟨(1,4),31763993136⟩,⟨(2,3),31763694096⟩,⟨(2,5),31767802896⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,3),(2,4),2,508225009680⟩]⟩,⟨[⟨(1,5),1985221168,3,5⟩,⟨(1,6),1985221168,3,6⟩],[⟨(1,5),(1,6),1,31827973168⟩]⟩,⟨[⟨(3,5),1985229328,3,5⟩,⟨(3,6),1985229328,3,6⟩],[⟨(3,5),(3,6),1,31830070288⟩]⟩,⟨[⟨(4,6),1985229328,4,6⟩],[]⟩]⟩
private theorem ready348 : r348.valid (C28ChordBounds.chord 10141282173668626891030519873546)=true :=
  C28LongCover.complete r348 (C28ChordBounds.chord 10141282173668626891030519873546) (by decide +kernel) (C28LongCover.check_sound r348 (by decide +kernel))
theorem value348 : Target.{u} 7 10141282173668626891030519873546 10141436919715339448002088272110 :=
  C28LongNumeric.leaf r348 (by decide) (by decide) ready348 (by decide +kernel) (by decide +kernel)
private def r349 : Rule 7 := ⟨1,1985229328,6,6636321,1,6,[⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,4),31763993136⟩,⟨(1,5),31767733296⟩,⟨(1,6),30908180496⟩,⟨(2,3),31763694096⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,6),31010931216⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,4),1985229328,2,4⟩,⟨(2,5),1985229328,2,5⟩],[⟨(2,4),(2,5),1,31768871984⟩]⟩,⟨[⟨(4,6),1985229328,4,6⟩],[]⟩]⟩
private theorem ready349 : r349.valid (C28ChordBounds.chord 10141282173668626891099238301706)=true :=
  C28LongCover.complete r349 (C28ChordBounds.chord 10141282173668626891099238301706) (by decide +kernel) (C28LongCover.check_sound r349 (by decide +kernel))
theorem value349 : Target.{u} 7 10141282173668626891099238301706 10141436919715339448070807748846 :=
  C28LongNumeric.leaf r349 (by decide) (by decide) ready349 (by decide +kernel) (by decide +kernel)
private def r350 : Rule 7 := ⟨1,1985229328,5,484675,3,7,[⟨(3,4),31764001296⟩,⟨(3,7),32267133456⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(3,5),1985229328,3,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(3,5),(4,6),2,509294948880⟩]⟩,⟨[⟨(3,6),1985229328,3,6⟩,⟨(4,7),1985229328,4,7⟩],[⟨(3,6),(4,7),2,520855499280⟩]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready350 : r350.valid (C28ChordBounds.chord 10141282173668590862508377767938)=true :=
  C28LongCover.complete r350 (C28ChordBounds.chord 10141282173668590862508377767938) (by decide +kernel) (C28LongCover.check_sound r350 (by decide +kernel))
theorem value350 : Target.{u} 7 10141282173668590862508377767938 10141282174849182483981713277166 :=
  C28LongNumeric.leaf r350 (by decide) (by decide) ready350 (by decide +kernel) (by decide +kernel)
private def r351 : Rule 7 := ⟨1,1985229328,5,484675,3,7,[⟨(3,4),31764001296⟩,⟨(3,7),32267133456⟩,⟨(4,5),31767933456⟩,⟨(4,7),32285012496⟩,⟨(5,6),31815119376⟩,⟨(5,7),32300556816⟩,⟨(6,7),32318435856⟩],[⟨[⟨(3,5),1985229328,3,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(3,5),(4,6),2,509294948880⟩]⟩,⟨[⟨(3,6),1985229328,3,6⟩],[]⟩]⟩
private theorem ready351 : r351.valid (C28ChordBounds.chord 10141282173668608876906887249922)=true :=
  C28LongCover.complete r351 (C28ChordBounds.chord 10141282173668608876906887249922) (by decide +kernel) (C28LongCover.check_sound r351 (by decide +kernel))
theorem value351 : Target.{u} 7 10141282173668608876906887249922 10141282174849200498380222759150 :=
  C28LongNumeric.leaf r351 (by decide) (by decide) ready351 (by decide +kernel) (by decide +kernel)
private def r352 : Rule 7 := ⟨1,1985229328,5,484675,3,7,[⟨(3,4),31764001296⟩,⟨(3,6),31477752336⟩,⟨(3,7),32267133456⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(3,5),1985229328,3,5⟩,⟨(4,7),1985229328,4,7⟩],[⟨(3,5),(4,7),2,520823857680⟩]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready352 : r352.valid (C28ChordBounds.chord 10141436916173501535042740158466)=true :=
  C28LongCover.complete r352 (C28ChordBounds.chord 10141436916173501535042740158466) (by decide +kernel) (C28LongCover.check_sound r352 (by decide +kernel))
theorem value352 : Target.{u} 7 10141436916173501535042740158466 10141436917354111170914585149670 :=
  C28LongNumeric.leaf r352 (by decide) (by decide) ready352 (by decide +kernel) (by decide +kernel)
private def r353 : Rule 7 := ⟨1,1985229328,5,484401,1,7,[⟨(1,4),31509923856⟩,⟨(1,6),31477360656⟩,⟨(1,7),32231543856⟩,⟨(3,4),31764001296⟩,⟨(3,6),31477752336⟩,⟨(3,7),32267133456⟩,⟨(4,6),31516275216⟩,⟨(6,7),32318435856⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(4,7),1985229328,4,7⟩],[⟨(1,3),(4,7),2,520855107600⟩]⟩]⟩
private theorem ready353 : r353.valid (C28ChordBounds.chord 10141436916173501535042740158474)=true :=
  C28LongCover.complete r353 (C28ChordBounds.chord 10141436916173501535042740158474) (by decide +kernel) (C28LongCover.check_sound r353 (by decide +kernel))
theorem value353 : Target.{u} 7 10141436916173501535042740158474 10141436917354111170914585149678 :=
  C28LongNumeric.leaf r353 (by decide) (by decide) ready353 (by decide +kernel) (by decide +kernel)
private def r354 : Rule 7 := ⟨1,1985229328,5,484675,3,7,[⟨(3,4),31764001296⟩,⟨(3,7),32267133456⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(5,7),32300541456⟩,⟨(6,7),32318435856⟩],[⟨[⟨(3,5),1985229328,3,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(3,5),(4,6),2,509294948880⟩]⟩,⟨[⟨(3,6),1985229328,3,6⟩,⟨(4,7),1985229328,4,7⟩],[⟨(3,6),(4,7),2,520855499280⟩]⟩]⟩
private theorem ready354 : r354.valid (C28ChordBounds.chord 10141282173668590862508381962242)=true :=
  C28LongCover.complete r354 (C28ChordBounds.chord 10141282173668590862508381962242) (by decide +kernel) (C28LongCover.check_sound r354 (by decide +kernel))
theorem value354 : Target.{u} 7 10141282173668590862508381962242 10141282174849200498380226953454 :=
  C28LongNumeric.leaf r354 (by decide) (by decide) ready354 (by decide +kernel) (by decide +kernel)
private def r355 : Rule 7 := ⟨1,1985229328,6,5517840,0,5,[⟨(0,1),31763669376⟩,⟨(0,4),31508804736⟩,⟨(0,5),31694472576⟩,⟨(1,2),31763671056⟩,⟨(1,4),31509923856⟩,⟨(1,5),31712368656⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(0,2),1985229328,0,2⟩,⟨(1,3),1985229328,1,3⟩],[⟨(0,2),(1,3),2,508219167360⟩]⟩,⟨[⟨(0,3),1985229328,0,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(0,3),(2,4),2,504141267840⟩]⟩,⟨[⟨(2,5),1985229328,2,5⟩],[]⟩,⟨[⟨(3,5),1985229328,3,5⟩],[]⟩]⟩
private theorem ready355 : r355.valid (C28ChordBounds.chord 10141436916173501535042744352770)=true :=
  C28LongCover.complete r355 (C28ChordBounds.chord 10141436916173501535042744352770) (by decide +kernel) (C28LongCover.check_sound r355 (by decide +kernel))
theorem value355 : Target.{u} 7 10141436916173501535042744352770 10141436917354111170914589343982 :=
  C28LongNumeric.leaf r355 (by decide) (by decide) ready355 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC28Long7
