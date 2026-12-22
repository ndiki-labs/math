module
import all Erdos556External.EvenPaidNumerics
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private paid profile certificate for the half-length 41. -/
namespace Erdos556External.EvenPaidProfileData41

open Erdos556External.Even47Numerics (order pairs)
open Erdos556External.EvenPaidNumerics
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<163 then
    if s<81 then
      if s<40 then
        if s<20 then
          if s<10 then
            if s<5 then
              if s<2 then
                0+0*(s-0)
              else
                if s<3 then
                  1
                else
                  3+3*(s-3)
            else
              if s<7 then
                10+5*(s-5)
              else
                if s<8 then
                  21
                else
                  28+8*(s-8)
          else
            if s<15 then
              if s<12 then
                45+10*(s-10)
              else
                if s<13 then
                  66
                else
                  78+13*(s-13)
            else
              if s<17 then
                105+15*(s-15)
              else
                if s<18 then
                  136
                else
                  153+18*(s-18)
        else
          if s<30 then
            if s<25 then
              if s<22 then
                190+20*(s-20)
              else
                if s<23 then
                  231
                else
                  253+23*(s-23)
            else
              if s<27 then
                300+25*(s-25)
              else
                if s<28 then
                  351
                else
                  378+28*(s-28)
          else
            if s<35 then
              if s<32 then
                435+30*(s-30)
              else
                if s<33 then
                  496
                else
                  528+33*(s-33)
            else
              if s<37 then
                595+35*(s-35)
              else
                if s<38 then
                  666
                else
                  703+38*(s-38)
      else
        if s<60 then
          if s<50 then
            if s<45 then
              if s<42 then
                780+40*(s-40)
              else
                if s<43 then
                  861
                else
                  903+43*(s-43)
            else
              if s<47 then
                990+45*(s-45)
              else
                if s<48 then
                  1081
                else
                  1128+48*(s-48)
          else
            if s<55 then
              if s<52 then
                1225+50*(s-50)
              else
                if s<53 then
                  1326
                else
                  1378+53*(s-53)
            else
              if s<57 then
                1485+55*(s-55)
              else
                if s<58 then
                  1596
                else
                  1653+58*(s-58)
        else
          if s<70 then
            if s<65 then
              if s<62 then
                1770+60*(s-60)
              else
                if s<63 then
                  1891
                else
                  1953+63*(s-63)
            else
              if s<67 then
                2080+65*(s-65)
              else
                if s<68 then
                  2211
                else
                  2278+68*(s-68)
          else
            if s<75 then
              if s<72 then
                2415+70*(s-70)
              else
                if s<73 then
                  2556
                else
                  2628+73*(s-73)
            else
              if s<78 then
                if s<76 then
                  2775
                else
                  2850+76*(s-76)
              else
                if s<79 then
                  3003
                else
                  3081+79*(s-79)
    else
      if s<122 then
        if s<101 then
          if s<91 then
            if s<86 then
              if s<83 then
                3240+1*(s-81)
              else
                if s<84 then
                  3243
                else
                  3246+4*(s-84)
            else
              if s<88 then
                3255+6*(s-86)
              else
                if s<89 then
                  3268
                else
                  3276+9*(s-89)
          else
            if s<96 then
              if s<93 then
                3295+11*(s-91)
              else
                if s<94 then
                  3318
                else
                  3331+14*(s-94)
            else
              if s<98 then
                3360+16*(s-96)
              else
                if s<99 then
                  3393
                else
                  3411+19*(s-99)
        else
          if s<111 then
            if s<106 then
              if s<103 then
                3450+21*(s-101)
              else
                if s<104 then
                  3493
                else
                  3516+24*(s-104)
            else
              if s<108 then
                3565+26*(s-106)
              else
                if s<109 then
                  3618
                else
                  3646+29*(s-109)
          else
            if s<116 then
              if s<113 then
                3705+31*(s-111)
              else
                if s<114 then
                  3768
                else
                  3801+34*(s-114)
            else
              if s<119 then
                if s<117 then
                  3870
                else
                  3906+37*(s-117)
              else
                if s<120 then
                  3981
                else
                  4020+40*(s-120)
      else
        if s<142 then
          if s<132 then
            if s<127 then
              if s<124 then
                4101+42*(s-122)
              else
                if s<125 then
                  4186
                else
                  4230+45*(s-125)
            else
              if s<129 then
                4321+47*(s-127)
              else
                if s<130 then
                  4416
                else
                  4465+50*(s-130)
          else
            if s<137 then
              if s<134 then
                4566+52*(s-132)
              else
                if s<135 then
                  4671
                else
                  4725+55*(s-135)
            else
              if s<139 then
                4836+57*(s-137)
              else
                if s<140 then
                  4951
                else
                  5010+60*(s-140)
        else
          if s<152 then
            if s<147 then
              if s<144 then
                5131+62*(s-142)
              else
                if s<145 then
                  5256
                else
                  5320+65*(s-145)
            else
              if s<149 then
                5451+67*(s-147)
              else
                if s<150 then
                  5586
                else
                  5655+70*(s-150)
          else
            if s<157 then
              if s<154 then
                5796+72*(s-152)
              else
                if s<155 then
                  5941
                else
                  6015+75*(s-155)
            else
              if s<160 then
                if s<158 then
                  6166
                else
                  6243+78*(s-158)
              else
                if s<161 then
                  6400
                else
                  6480+81*(s-161)
  else
    if s<244 then
      if s<203 then
        if s<183 then
          if s<173 then
            if s<168 then
              6743+47*(s-163)
            else
              6978+48*(s-168)
          else
            if s<178 then
              if s<175 then
                7219+49*(s-173)
              else
                if s<176 then
                  7317
                else
                  7366+50*(s-176)
            else
              if s<180 then
                7466+50*(s-178)
              else
                7566+51*(s-180)
        else
          if s<193 then
            if s<188 then
              if s<185 then
                7719+51*(s-183)
              else
                7822+52*(s-185)
            else
              7978+53*(s-188)
          else
            if s<198 then
              if s<195 then
                8244+54*(s-193)
              else
                if s<196 then
                  8352
                else
                  8406+55*(s-196)
            else
              if s<200 then
                8516+55*(s-198)
              else
                8626+56*(s-200)
      else
        if s<223 then
          if s<213 then
            if s<208 then
              if s<205 then
                8794+56*(s-203)
              else
                8907+57*(s-205)
            else
              9078+58*(s-208)
          else
            if s<218 then
              if s<215 then
                9369+59*(s-213)
              else
                if s<216 then
                  9487
                else
                  9546+60*(s-216)
            else
              if s<220 then
                9666+60*(s-218)
              else
                if s<221 then
                  9786
                else
                  9847+82*(s-221)
        else
          if s<233 then
            if s<228 then
              if s<225 then
                9993+61*(s-223)
              else
                10116+62*(s-225)
            else
              10302+63*(s-228)
          else
            if s<238 then
              if s<235 then
                10618+64*(s-233)
              else
                if s<236 then
                  10746
                else
                  10810+65*(s-236)
            else
              if s<241 then
                10940+65*(s-238)
              else
                11136+66*(s-241)
    else
      if s<285 then
        if s<264 then
          if s<254 then
            if s<249 then
              11334+67*(s-244)
            else
              if s<251 then
                11670+68*(s-249)
              else
                if s<252 then
                  11806
                else
                  11874+69*(s-252)
          else
            if s<259 then
              if s<256 then
                12012+69*(s-254)
              else
                12150+70*(s-256)
            else
              if s<261 then
                12360+70*(s-259)
              else
                12501+71*(s-261)
        else
          if s<274 then
            if s<269 then
              12714+72*(s-264)
            else
              if s<271 then
                13075+73*(s-269)
              else
                if s<272 then
                  13221
                else
                  13294+74*(s-272)
          else
            if s<279 then
              if s<276 then
                13442+74*(s-274)
              else
                13590+75*(s-276)
            else
              if s<282 then
                if s<280 then
                  13815
                else
                  13890+76*(s-280)
              else
                14042+76*(s-282)
      else
        if s<305 then
          if s<295 then
            if s<290 then
              if s<287 then
                14271+77*(s-285)
              else
                if s<288 then
                  14425
                else
                  14502+78*(s-288)
            else
              if s<292 then
                14658+78*(s-290)
              else
                14814+79*(s-292)
          else
            if s<300 then
              if s<297 then
                15051+79*(s-295)
              else
                15210+80*(s-297)
            else
              15450+81*(s-300)
        else
          if s<315 then
            if s<310 then
              if s<307 then
                15856+82*(s-305)
              else
                if s<308 then
                  16020
                else
                  16102+83*(s-308)
            else
              if s<312 then
                16268+83*(s-310)
              else
                16434+84*(s-312)
          else
            if s<320 then
              if s<317 then
                16686+84*(s-315)
              else
                16855+85*(s-317)
            else
              if s<323 then
                17110+86*(s-320)
              else
                if s<324 then
                  17368
                else
                  17454+87*(s-324)

private theorem slice_0 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 14=true := by decide +kernel

private theorem slice_15 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 15=true := by decide +kernel

private theorem slice_16 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 16=true := by decide +kernel

private theorem slice_17 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 17=true := by decide +kernel

private theorem slice_18 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 18=true := by decide +kernel

private theorem slice_19 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 19=true := by decide +kernel

private theorem slice_20 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 20=true := by decide +kernel

private theorem slice_21 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 21=true := by decide +kernel

private theorem slice_22 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 22=true := by decide +kernel

private theorem slice_23 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 23=true := by decide +kernel

private theorem slice_24 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 24=true := by decide +kernel

private theorem slice_25 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 25=true := by decide +kernel

private theorem slice_26 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 26=true := by decide +kernel

private theorem slice_27 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 27=true := by decide +kernel

private theorem slice_28 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 28=true := by decide +kernel

private theorem slice_29 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 29=true := by decide +kernel

private theorem slice_30 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 30=true := by decide +kernel

private theorem slice_31 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 31=true := by decide +kernel

private theorem slice_32 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 32=true := by decide +kernel

private theorem slice_33 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 33=true := by decide +kernel

private theorem slice_34 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 34=true := by decide +kernel

private theorem slice_35 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 35=true := by decide +kernel

private theorem slice_36 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 36=true := by decide +kernel

private theorem slice_37 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 37=true := by decide +kernel

private theorem slice_38 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 38=true := by decide +kernel

private theorem slice_39 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 39=true := by decide +kernel

private theorem slice_40 :
    FiniteBooleanRows.slice 326 8 (row 41 values) 40=true := by decide +kernel

private theorem rows : (List.range (order 41+1)).all (row 41 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 8) (by decide)
  intro i within
  change i<41 at within
  have alternatives : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14
    ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨
    i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨ i=32 ∨ i=33 ∨ i=34 ∨ i=35 ∨ i=36 ∨ i=37 ∨ i=38 ∨ i=39 ∨ i=40 := by omega
  rcases alternatives with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact slice_0
  · exact slice_1
  · exact slice_2
  · exact slice_3
  · exact slice_4
  · exact slice_5
  · exact slice_6
  · exact slice_7
  · exact slice_8
  · exact slice_9
  · exact slice_10
  · exact slice_11
  · exact slice_12
  · exact slice_13
  · exact slice_14
  · exact slice_15
  · exact slice_16
  · exact slice_17
  · exact slice_18
  · exact slice_19
  · exact slice_20
  · exact slice_21
  · exact slice_22
  · exact slice_23
  · exact slice_24
  · exact slice_25
  · exact slice_26
  · exact slice_27
  · exact slice_28
  · exact slice_29
  · exact slice_30
  · exact slice_31
  · exact slice_32
  · exact slice_33
  · exact slice_34
  · exact slice_35
  · exact slice_36
  · exact slice_37
  · exact slice_38
  · exact slice_39
  · exact slice_40

theorem profile : Nonempty (Profile 41) :=
  profile_from_rows 41 (by decide) values rows (by decide +kernel)

#print axioms profile

end Erdos556External.EvenPaidProfileData41
