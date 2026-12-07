// SPDX-License-Identifier: MIT
pragma solidity 0.8.28;

/// Storage counter. Runtime only (no constructor).
contract Counter {
    uint256 public n;

    function inc() external {
        n += 1;
    }

    function add(uint256 x) external {
        n += x;
    }
}

contract Echo {
    function who() external view returns (address) {
        return msg.sender;
    }
}

contract Forwarder {
    function forwardWho(address t) external view returns (address) {
        return Echo(t).who();
    }
}

contract Vault {
    uint256 public x;

    function set(uint256 v) external {
        x = v;
    }
}

contract Delegator {
    uint256 public x;

    function setVia(address lib, uint256 v) external {
        (bool ok, ) = lib.delegatecall(abi.encodeWithSignature("set(uint256)", v));
        require(ok);
    }
}

contract Guard {
    uint256 public x;

    function bump() external {
        x += 1;
    }
}

contract Probe {
    function tryBump(address g) external returns (bool ok) {
        (ok, ) = g.staticcall(abi.encodeWithSignature("bump()"));
    }
}

contract Tip {
    uint256 public total;

    function pay() external payable {
        total += msg.value;
    }
}

contract Math {
    function add(uint256 a, uint256 b) external pure returns (uint256) {
        return a + b;
    }
}
