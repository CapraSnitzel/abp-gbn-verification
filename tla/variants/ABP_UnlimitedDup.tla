---- MODULE ABP_UnlimitedDup ----

\* ABP liveness without the finite-duplication premise.
EXTENDS ABP

\* Expected to fail: duplication can starve the receiver.
NaiveLiveness == <>(output = Input)
====