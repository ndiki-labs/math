module
import all C26LongNumeric
import all C28LongCover

namespace Erdos556External.TeamC26Long7
open C28LongRuleData C26LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

private def r353 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31763693856⟩,⟨(1,4),31763993376⟩,⟨(1,5),31767733056⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,5),31767794496⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩],[⟨[⟨(3,5),1985229328,3,5⟩],[]⟩]⟩
private theorem ready353 : r353.valid (C28ChordBounds.chord 10141282173668590862233500385302)=true :=
  C28LongCover.complete r353 (C28ChordBounds.chord 10141282173668590862233500385302) (by decide +kernel) (C28LongCover.check_sound r353 (by decide +kernel))
theorem value353 : Target.{u} 7 10141282173668590862233500385302 10141436919715294412143249326334 :=
  C26LongNumeric.leaf r353 (by decide) (by decide) ready353 (by decide +kernel) (by decide +kernel)
private def r354 : Rule 7 := ⟨1,1985229328,5,480306,2,7,[⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,5),31767794496⟩,⟨(2,7),32249239056⟩,⟨(3,4),31764001296⟩,⟨(3,5),31694488896⟩,⟨(3,7),32264774976⟩,⟨(4,5),31767933456⟩,⟨(5,7),32302506816⟩],[⟨[⟨(4,7),1985229328,4,7⟩],[]⟩]⟩
private theorem ready354 : r354.valid (C28ChordBounds.chord 10141282173668590862233504579602)=true :=
  C28LongCover.complete r354 (C28ChordBounds.chord 10141282173668590862233504579602) (by decide +kernel) (C28LongCover.check_sound r354 (by decide +kernel))
theorem value354 : Target.{u} 7 10141282173668590862233504579602 10141436919715294412143253520638 :=
  C26LongNumeric.leaf r354 (by decide) (by decide) ready354 (by decide +kernel) (by decide +kernel)
private def r355 : Rule 7 := ⟨1,1985229328,5,414753,1,6,[⟨(1,2),31763671056⟩,⟨(1,4),31762552896⟩,⟨(1,5),31767733056⟩,⟨(1,6),31810794816⟩,⟨(2,4),31762711056⟩,⟨(2,5),31767794496⟩,⟨(2,6),31811777856⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814136336⟩,⟨(5,6),31815119376⟩],[]⟩
private theorem ready355 : r355.valid (C28ChordBounds.chord 10141282173668599869432755126290)=true :=
  C28LongCover.complete r355 (C28ChordBounds.chord 10141282173668599869432755126290) (by decide +kernel) (C28LongCover.check_sound r355 (by decide +kernel))
theorem value355 : Target.{u} 7 10141282173668599869432755126290 10141436919715303419342508261630 :=
  C26LongNumeric.leaf r355 (by decide) (by decide) ready355 (by decide +kernel) (by decide +kernel)
private def r356 : Rule 7 := ⟨1,1985229328,6,6636321,1,6,[⟨(1,2),31763671056⟩,⟨(1,3),31761466176⟩,⟨(1,4),31761582096⟩,⟨(1,5),31767733056⟩,⟨(1,6),31810856256⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,5),31767794496⟩,⟨(2,6),31812043536⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814132496⟩,⟨(5,6),31815119376⟩],[⟨[⟨(3,5),1985229328,3,5⟩],[]⟩]⟩
private theorem ready356 : r356.valid (C28ChordBounds.chord 10141282173668590862370939338770)=true :=
  C28LongCover.complete r356 (C28ChordBounds.chord 10141282173668590862370939338770) (by decide +kernel) (C28LongCover.check_sound r356 (by decide +kernel))
theorem value356 : Target.{u} 7 10141282173668590862370939338770 10141436919715303419479947215102 :=
  C26LongNumeric.leaf r356 (by decide) (by decide) ready356 (by decide +kernel) (by decide +kernel)
theorem value365 : Target.{u} 7 10141282173668590862439658815506 10141436919715294412349411950846 :=
  C26LongNumeric.leaf r356 (by decide) (by decide) ready356 (by decide +kernel) (by decide +kernel)
private def r357 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,5),31767733056⟩,⟨(2,3),31763694096⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,4),1985229328,1,4⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,4),(2,5),2,508301625360⟩]⟩,⟨[⟨(2,4),1985229328,2,4⟩],[]⟩]⟩
private theorem ready357 : r357.valid (C28ChordBounds.chord 10141282173668590862302219337746)=true :=
  C28LongCover.complete r357 (C28ChordBounds.chord 10141282173668590862302219337746) (by decide +kernel) (C28LongCover.check_sound r357 (by decide +kernel))
theorem value357 : Target.{u} 7 10141282173668590862302219337746 10141282177210365725141661647094 :=
  C26LongNumeric.leaf r357 (by decide) (by decide) ready357 (by decide +kernel) (by decide +kernel)
private def r358 : Rule 7 := ⟨1,1985229328,5,484675,3,7,[⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,7),32267133456⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(3,6),1985229328,3,6⟩,⟨(4,7),1985229328,4,7⟩],[⟨(3,6),(4,7),2,520855499280⟩]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩]⟩
private theorem ready358 : r358.valid (C28ChordBounds.chord 10141282173668590862577097244674)=true :=
  C28LongCover.complete r358 (C28ChordBounds.chord 10141282173668590862577097244674) (by decide +kernel) (C28LongCover.check_sound r358 (by decide +kernel))
theorem value358 : Target.{u} 7 10141282173668590862577097244690 10141282177210365725416539554038 :=
  C26LongNumeric.leaf r358 (by decide) (by decide) ready358 (by decide +kernel) (by decide +kernel)
private def r360 : Rule 7 := ⟨1,1985229328,5,414769,1,6,[⟨(1,3),31763609616⟩,⟨(1,5),31767733056⟩,⟨(1,6),31516074816⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,6),31516213776⟩,⟨(4,5),31767933456⟩,⟨(4,6),31516275216⟩,⟨(5,6),31815119376⟩],[⟨[⟨(1,4),1985229328,1,4⟩],[]⟩]⟩
private theorem ready360 : r360.valid (C28ChordBounds.chord 10141436916173501534836581728274)=true :=
  C28LongCover.complete r360 (C28ChordBounds.chord 10141436916173501534836581728274) (by decide +kernel) (C28LongCover.check_sound r360 (by decide +kernel))
theorem value360 : Target.{u} 7 10141436916173501534836581728274 10141436919715276397950901944574 :=
  C26LongNumeric.leaf r360 (by decide) (by decide) ready360 (by decide +kernel) (by decide +kernel)
private def r362 : Rule 7 := ⟨1,1985229328,5,480305,1,7,[⟨(1,3),31763609616⟩,⟨(1,4),30658611216⟩,⟨(1,5),31728097296⟩,⟨(1,7),32231351616⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,7),32269222416⟩,⟨(4,5),31767933456⟩,⟨(4,7),32285012496⟩,⟨(5,7),32302645776⟩],[]⟩
private theorem ready362 : r362.valid (C28ChordBounds.chord 10141282173668608877250484633618)=true :=
  C28LongCover.complete r362 (C28ChordBounds.chord 10141282173668608877250484633618) (by decide +kernel) (C28LongCover.check_sound r362 (by decide +kernel))
theorem value362 : Target.{u} 7 10141282173668608877250484633618 10141436919715294412349411426558 :=
  C26LongNumeric.leaf r362 (by decide) (by decide) ready362 (by decide +kernel) (by decide +kernel)
private def r363 : Rule 7 := ⟨1,1985229328,5,344865,1,5,[⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,5),31767736896⟩,⟨(2,3),31763694096⟩,⟨(2,4),31763997456⟩,⟨(2,5),31767806736⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(4,5),31767933456⟩],[⟨[⟨(1,4),1985229328,1,4⟩],[]⟩]⟩
private theorem ready363 : r363.valid (C28ChordBounds.chord 10141282173668590862302219862034)=true :=
  C28LongCover.complete r363 (C28ChordBounds.chord 10141282173668590862302219862034) (by decide +kernel) (C28LongCover.check_sound r363 (by decide +kernel))
theorem value363 : Target.{u} 7 10141282173668590862302219862034 10141436919715294412211968803070 :=
  C26LongNumeric.leaf r363 (by decide) (by decide) ready363 (by decide +kernel) (by decide +kernel)
private def r364 : Rule 7 := ⟨1,1985229328,5,340496,0,5,[⟨(0,1),31763669376⟩,⟨(0,2),31763665536⟩,⟨(0,3),31763600256⟩,⟨(0,5),31695455616⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,5),31767736896⟩,⟨(2,3),31763694096⟩,⟨(2,5),31767806736⟩,⟨(3,5),31767872016⟩],[]⟩
private theorem ready364 : r364.valid (C28ChordBounds.chord 10141282173668590862302224056338)=true :=
  C28LongCover.complete r364 (C28ChordBounds.chord 10141282173668590862302224056338) (by decide +kernel) (C28LongCover.check_sound r364 (by decide +kernel))
theorem value364 : Target.{u} 7 10141282173668590862302224056338 10141436919715294412211972997374 :=
  C26LongNumeric.leaf r364 (by decide) (by decide) ready364 (by decide +kernel) (by decide +kernel)
private def r366 : Rule 7 := ⟨1,1985229328,5,414769,1,6,[⟨(1,3),31763609616⟩,⟨(1,4),31762565136⟩,⟨(1,5),31767733056⟩,⟨(1,6),31810794816⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,6),31813091856⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814136336⟩,⟨(5,6),31815119376⟩],[]⟩
private theorem ready366 : r366.valid (C28ChordBounds.chord 10141282173668599869501474078738)=true :=
  C28LongCover.complete r366 (C28ChordBounds.chord 10141282173668599869501474078738) (by decide +kernel) (C28LongCover.check_sound r366 (by decide +kernel))
theorem value366 : Target.{u} 7 10141282173668599869501474078738 10141436919715303419548662497470 :=
  C26LongNumeric.leaf r366 (by decide) (by decide) ready366 (by decide +kernel) (by decide +kernel)
private def r367 : Rule 7 := ⟨1,1985229328,6,7754801,1,7,[⟨(1,3),31763609616⟩,⟨(1,4),31762565136⟩,⟨(1,5),31767733056⟩,⟨(1,6),31810794816⟩,⟨(1,7),32231404896⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(3,6),31813091856⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814136336⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(3,7),1985167888,4,7⟩],[]⟩,⟨[⟨(4,7),1985229328,4,7⟩],[]⟩,⟨[⟨(5,7),1985229328,5,7⟩],[]⟩]⟩
private theorem ready367 : r367.valid (C28ChordBounds.chord 10141282173668599869501474078802)=true :=
  C28LongCover.complete r367 (C28ChordBounds.chord 10141282173668599869501474078802) (by decide +kernel) (C28LongCover.check_sound r367 (by decide +kernel))
theorem value367 : Target.{u} 7 10141282173668599869501474078802 10141436919715303419548662497534 :=
  C26LongNumeric.leaf r367 (by decide) (by decide) ready367 (by decide +kernel) (by decide +kernel)
private def r368 : Rule 7 := ⟨1,1985229328,6,5517840,0,5,[⟨(0,1),31763669376⟩,⟨(0,3),31694541696⟩,⟨(0,4),31694476416⟩,⟨(0,5),31694534016⟩,⟨(1,2),31763671056⟩,⟨(1,3),31763609616⟩,⟨(1,4),31762565136⟩,⟨(1,5),31700890176⟩,⟨(2,3),31763694096⟩,⟨(2,4),31762711056⟩,⟨(2,5),31694803776⟩,⟨(3,4),31764001296⟩,⟨(3,5),31767872016⟩,⟨(4,5),31767933456⟩],[⟨[⟨(0,2),1985229328,0,2⟩],[]⟩]⟩
private theorem ready368 : r368.valid (C28ChordBounds.chord 10141282173668599869501478273042)=true :=
  C28LongCover.complete r368 (C28ChordBounds.chord 10141282173668599869501478273042) (by decide +kernel) (C28LongCover.check_sound r368 (by decide +kernel))
theorem value368 : Target.{u} 7 10141282173668599869501478273042 10141436919715303419548666691838 :=
  C26LongNumeric.leaf r368 (by decide) (by decide) ready368 (by decide +kernel) (by decide +kernel)
private def r369 : Rule 7 := ⟨1,1985229328,6,6636321,1,6,[⟨(1,2),31763671056⟩,⟨(1,5),31767733056⟩,⟨(2,3),31763694096⟩,⟨(2,6),31811912976⟩,⟨(3,4),31764001296⟩,⟨(3,6),31812883776⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,3),(2,4),2,508225009680⟩]⟩,⟨[⟨(1,4),1985229328,1,4⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,4),(2,5),2,508301625360⟩]⟩,⟨[⟨(1,6),1985028928,4,6⟩,⟨(3,5),1985229328,3,5⟩],[⟨(1,6),(3,5),2,508972733760⟩]⟩,⟨[⟨(4,6),1985229328,4,6⟩],[]⟩]⟩
private theorem ready369 : r369.valid (C28ChordBounds.chord 10141282173668590862233501958162)=true :=
  C28LongCover.complete r369 (C28ChordBounds.chord 10141282173668590862233501958162) (by decide +kernel) (C28LongCover.check_sound r369 (by decide +kernel))
theorem value369 : Target.{u} 7 10141282173668590862233501958162 10141436919715303419136347734270 :=
  C26LongNumeric.leaf r369 (by decide) (by decide) ready369 (by decide +kernel) (by decide +kernel)
private def r370 : Rule 7 := ⟨1,1985229328,6,6636321,1,6,[⟨(1,2),31763671056⟩,⟨(1,3),31761466176⟩,⟨(1,4),31761582096⟩,⟨(1,5),31767733056⟩,⟨(1,6),31810986816⟩,⟨(2,3),31763694096⟩,⟨(2,6),31811912976⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(4,6),31814001936⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,4),1985229328,2,4⟩,⟨(3,5),1985229328,3,5⟩],[⟨(2,4),(3,5),2,508302754320⟩]⟩,⟨[⟨(2,5),1985229328,2,5⟩],[]⟩]⟩
private theorem ready370 : r370.valid (C28ChordBounds.chord 10141282173668590862370940911634)=true :=
  C28LongCover.complete r370 (C28ChordBounds.chord 10141282173668590862370940911634) (by decide +kernel) (C28LongCover.check_sound r370 (by decide +kernel))
theorem value370 : Target.{u} 7 10141282173668590862370940911634 10141436919715303419273786687742 :=
  C26LongNumeric.leaf r370 (by decide) (by decide) ready370 (by decide +kernel) (by decide +kernel)
private def r371 : Rule 7 := ⟨1,1985229328,6,5517840,0,5,[⟨(0,1),31763669376⟩,⟨(0,2),31697678976⟩,⟨(0,4),31760462976⟩,⟨(0,5),31694472576⟩,⟨(1,2),31763671056⟩,⟨(1,5),31767733056⟩,⟨(2,3),31763694096⟩,⟨(2,5),31697937216⟩,⟨(3,4),31764001296⟩,⟨(3,5),31694488896⟩,⟨(4,5),31767933456⟩],[⟨[⟨(0,3),1985229328,0,3⟩,⟨(1,4),1985229328,1,4⟩],[⟨(0,3),(1,4),2,508224938880⟩]⟩,⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,3),(2,4),2,508225009680⟩]⟩]⟩
private theorem ready371 : r371.valid (C28ChordBounds.chord 10141282173668590862233506152466)=true :=
  C28LongCover.complete r371 (C28ChordBounds.chord 10141282173668590862233506152466) (by decide +kernel) (C28LongCover.check_sound r371 (by decide +kernel))
theorem value371 : Target.{u} 7 10141282173668590862233506152466 10141436919715303419273790882046 :=
  C26LongNumeric.leaf r371 (by decide) (by decide) ready371 (by decide +kernel) (by decide +kernel)
private def r372 : Rule 7 := ⟨1,1985229328,7,124076833,1,7,[⟨(1,2),31763671056⟩,⟨(1,3),31712613696⟩,⟨(1,5),31712368656⟩,⟨(1,7),32234677056⟩,⟨(2,3),31763694096⟩,⟨(2,6),31811912976⟩,⟨(3,4),31764001296⟩,⟨(3,5),31710348096⟩,⟨(3,6),31812883776⟩,⟨(3,7),32267133456⟩,⟨(4,5),31767933456⟩,⟨(4,7),32282666256⟩,⟨(5,6),31815119376⟩,⟨(6,7),32318435856⟩],[⟨[⟨(1,4),1985229328,1,4⟩,⟨(2,5),1985229328,2,5⟩],[⟨(1,4),(2,5),2,508301625360⟩]⟩,⟨[⟨(1,6),1985028928,4,6⟩,⟨(2,7),1982022928,5,7⟩],[⟨(1,6),(2,7),2,520282794000⟩]⟩,⟨[⟨(2,4),1985229328,2,4⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩,⟨(5,7),1985229328,5,7⟩],[⟨(4,6),(5,7),2,521142546960⟩]⟩]⟩
private theorem ready372 : r372.valid (C28ChordBounds.chord 10141282173668590862508379865106)=true :=
  C28LongCover.complete r372 (C28ChordBounds.chord 10141282173668590862508379865106) (by decide +kernel) (C28LongCover.check_sound r372 (by decide +kernel))
theorem value372 : Target.{u} 7 10141282173668590862508379865106 10141436919715303419548668788990 :=
  C26LongNumeric.leaf r372 (by decide) (by decide) ready372 (by decide +kernel) (by decide +kernel)
private def r373 : Rule 7 := ⟨1,1985229328,6,6636321,1,6,[⟨(1,2),31763671056⟩,⟨(1,5),31767733056⟩,⟨(1,6),30905230656⟩,⟨(2,3),31763694096⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(1,3),1985229328,1,3⟩,⟨(2,4),1985229328,2,4⟩],[⟨(1,3),(2,4),2,508225009680⟩]⟩,⟨[⟨(1,4),1985229328,1,4⟩,⟨(2,5),1985229328,2,5⟩,⟨(3,6),1985229328,3,6⟩],[⟨(1,4),(2,5),2,508301625360⟩,⟨(1,4),(3,6),1,31027709968⟩,⟨(2,5),(3,6),2,509276946960⟩]⟩,⟨[⟨(3,5),1985229328,3,5⟩,⟨(4,6),1985229328,4,6⟩],[⟨(3,5),(4,6),2,509294948880⟩]⟩]⟩
private theorem ready373 : r373.valid (C28ChordBounds.chord 10141282173668626891030518824978)=true :=
  C28LongCover.complete r373 (C28ChordBounds.chord 10141282173668626891030518824978) (by decide +kernel) (C28LongCover.check_sound r373 (by decide +kernel))
theorem value373 : Target.{u} 7 10141282173668626891030518824978 10141436919715339448208244605182 :=
  C26LongNumeric.leaf r373 (by decide) (by decide) ready373 (by decide +kernel) (by decide +kernel)
private def r374 : Rule 7 := ⟨1,1985229328,6,6636321,1,6,[⟨(1,2),31763671056⟩,⟨(1,3),31761466176⟩,⟨(1,4),31761582096⟩,⟨(1,5),31767733056⟩,⟨(1,6),30905230656⟩,⟨(2,3),31763694096⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(3,6),31813030416⟩,⟨(4,5),31767933456⟩,⟨(4,6),30945989136⟩,⟨(5,6),31815119376⟩],[⟨[⟨(2,4),1985229328,2,4⟩,⟨(3,5),1985229328,3,5⟩],[⟨(2,4),(3,5),2,508302754320⟩]⟩,⟨[⟨(2,5),1985229328,2,5⟩],[]⟩]⟩
private theorem ready374 : r374.valid (C28ChordBounds.chord 10141282173668626891167957778450)=true :=
  C28LongCover.complete r374 (C28ChordBounds.chord 10141282173668626891167957778450) (by decide +kernel) (C28LongCover.check_sound r374 (by decide +kernel))
theorem value374 : Target.{u} 7 10141282173668626891167957778450 10141436919715339448345683558654 :=
  C26LongNumeric.leaf r374 (by decide) (by decide) ready374 (by decide +kernel) (by decide +kernel)
private def r375 : Rule 7 := ⟨1,1985229328,7,106181136,0,6,[⟨(0,1),31763669376⟩,⟨(0,2),30942827136⟩,⟨(0,4),30905095296⟩,⟨(0,5),31694472576⟩,⟨(1,2),31763671056⟩,⟨(1,5),31767733056⟩,⟨(1,6),30905230656⟩,⟨(2,3),31763694096⟩,⟨(2,4),30912304656⟩,⟨(2,6),30942855696⟩,⟨(3,4),31764001296⟩,⟨(3,5),31694488896⟩,⟨(4,5),31767933456⟩,⟨(5,6),31815119376⟩],[⟨[⟨(0,3),1985229328,0,3⟩,⟨(1,4),1985229328,1,4⟩,⟨(2,5),1985229328,2,5⟩],[⟨(0,3),(1,4),2,508224938880⟩,⟨(0,3),(2,5),2,507117912960⟩,⟨(1,4),(2,5),2,508301625360⟩]⟩,⟨[⟨(0,6),1931568448,0,3⟩],[]⟩,⟨[⟨(1,3),1985229328,1,3⟩],[]⟩,⟨[⟨(3,6),1985229328,3,6⟩],[]⟩,⟨[⟨(4,6),1985229328,4,6⟩],[]⟩]⟩
private theorem ready375 : r375.valid (C28ChordBounds.chord 10141282173668626891030523019282)=true :=
  C28LongCover.complete r375 (C28ChordBounds.chord 10141282173668626891030523019282) (by decide +kernel) (C28LongCover.check_sound r375 (by decide +kernel))
theorem value375 : Target.{u} 7 10141282173668626891030523019282 10141436919715339448345687752958 :=
  C26LongNumeric.leaf r375 (by decide) (by decide) ready375 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC26Long7
